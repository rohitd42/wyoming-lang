use super::*;

const DECLARED: &str = "declare void @f(ptr)\n@bytes.0.0 = private constant [1 x i8] c\"\\41\"\n@bytes.0.1 = private constant [1 x i8] c\"\\42\"\n";
fn text(body: &str) -> String {
    let lines: Vec<String> = body.split("; ").map(|l| if l.ends_with(':') { l.into() } else { format!("  {l}") }).collect();
    format!("{DECLARED}define i64 @this(ptr %a0, i64 %a1, ptr %a10) {{\nb0:\n{}\n}}\n", lines.join("\n"))
}
#[track_caller]
fn yes(a: &str, b: &str) {
    assert!(same(&text(a), &text(b)));
    assert!(same(&text(b), &text(a)));
}
#[track_caller]
fn no(a: &str, b: &str) {
    assert!(!same(&text(a), &text(b)));
    assert!(!same(&text(b), &text(a)));
}

#[test]
fn names_and_order_do_not_matter() {
    let a = "%t1 = add i64 %a1, 1; %t2 = mul i64 %t1, 3; store i64 %t2, ptr %a0; ret i64 %t1";
    yes(a, "%t7 = add i64 %a1, 1; br label %b4; b4:; %t1 = mul i64 %t7, 3; %t9 = add i64 %a1, 5; store i64 %t1, ptr %a0; ret i64 %t7");
    no(a, "%t1 = add i64 %a1, 2; %t2 = mul i64 %t1, 3; store i64 %t2, ptr %a0; ret i64 %t1");
    no(a, "%t1 = add i64 %a1, 1; %t2 = mul i64 %t1, 3; store i64 %t2, ptr %a0; ret i64 %t2");
    no(a, "%t1 = add i64 %a1, 1; %t2 = mul i64 %t1, 3; store i64 %t2, ptr %a10; ret i64 %t1");
    no(a, "%t1 = add i64 %a1, 1; ret i64 %t1");
}

#[test]
fn memory_changes() {
    let a = "%t1 = load i64, ptr %a0; store i64 1, ptr %a10; ret i64 %t1";
    yes(a, "%t5 = load i64, ptr %a0; %t6 = load i64, ptr %a0; store i64 1, ptr %a10; ret i64 %t6");
    no(a, "store i64 1, ptr %a10; %t1 = load i64, ptr %a0; ret i64 %t1");
    no("store i64 1, ptr %a10; store i64 2, ptr %a0; ret i64 0", "store i64 2, ptr %a0; store i64 1, ptr %a10; ret i64 0");
    no("call void @f(ptr %a0); ret i64 0", "call void @f(ptr %a0); call void @f(ptr %a0); ret i64 0");
    no("call void @f(ptr %a0); ret i64 0", "call void @g(ptr %a0); ret i64 0");
    no("call void @f(ptr @bytes.0.0); ret i64 0", "call void @f(ptr @bytes.0.1); ret i64 0");
    // A division may be undefined, so it is no use that nobody needs it.
    no("%t1 = udiv i64 1, %a1; ret i64 0", "ret i64 0");
}

#[test]
fn own_memory_is_told_apart() {
    let two = "%m0 = alloca [8 x i8]; %m1 = alloca [8 x i8]; ";
    yes(&format!("{two}call void @f(ptr %m0); ret i64 0"), &format!("{two}call void @f(ptr %m0); ret i64 0"));
    no(&format!("{two}call void @f(ptr %m0); ret i64 0"), &format!("{two}call void @f(ptr %m1); ret i64 0"));
    no("%m0 = alloca [8 x i8]; call void @f(ptr %m0); ret i64 0", "%m0 = alloca [9 x i8]; call void @f(ptr %m0); ret i64 0");
}

#[test]
fn every_path_counts() {
    let a = "%t1 = icmp eq i64 %a1, 0; br i1 %t1, label %b1, label %b2; b1:; br label %b3; b2:; br label %b3; b3:; %v1.3 = phi i64 [ 1, %b1 ], [ %a1, %b2 ]; ret i64 %v1.3";
    yes(a, "%t4 = icmp eq i64 %a1, 0; br i1 %t4, label %b1, label %b2; b1:; ret i64 1; b2:; ret i64 %a1");
    no(a, "%t4 = icmp eq i64 %a1, 0; br i1 %t4, label %b1, label %b2; b1:; ret i64 1; b2:; ret i64 1");
    no(a, "%t4 = icmp eq i64 %a1, 0; br i1 %t4, label %b2, label %b1; b1:; ret i64 1; b2:; ret i64 %a1");
    no(a, "%t4 = icmp eq i64 %a1, 0; br i1 %t4, label %b1, label %b2; b1:; unreachable; b2:; ret i64 %a1");
    // Two that depend on each other are set at once.
    let swap = |x: &str, y: &str| format!("br label %b1; b1:; %v1.1 = phi i64 [ 1, %b0 ]; %v2.1 = phi i64 [ 2, %b0 ]; br label %b2; b2:; %v1.2 = phi i64 [ {x}, %b1 ]; %v2.2 = phi i64 [ {y}, %b1 ]; ret i64 %v2.2");
    yes(&swap("%v2.1", "%v1.1"), "%t1 = icmp eq i64 %a1, 0; ret i64 1");
    no(&swap("%v2.1", "%v1.1"), "ret i64 2");
}

#[test]
fn a_loop_is_not_followed_forever() {
    no("br label %b1; b1:; br label %b1", "br label %b1; b1:; br label %b1");
}
