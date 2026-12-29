declare ptr @malloc(i64)
declare void @free(ptr)
declare ptr @realloc(ptr, i64)
define internal ptr @heap.new(i64 %size) {
  %none = icmp eq i64 %size, 0
  br i1 %none, label %empty, label %some
empty:
  ret ptr null
some:
  %new = call ptr @malloc(i64 %size)
  %full = icmp eq ptr %new, null
  br i1 %full, label %stop, label %done
stop:
  call void @abort() noreturn
  unreachable
done:
  ret ptr %new
}
define internal void @heap.free(ptr %old, i64 %size) {
  call void @free(ptr %old)
  ret void
}
define internal void @heap.grow(ptr %vec, i64 %size) {
  %room.at = getelementptr i8, ptr %vec, i64 8
  %count.at = getelementptr i8, ptr %vec, i64 16
  %room = load i64, ptr %room.at
  %count = load i64, ptr %count.at
  %fits = icmp ult i64 %count, %room
  %nothing = icmp eq i64 %size, 0
  %fine = or i1 %fits, %nothing
  br i1 %fine, label %done, label %more
more:
  %twice = mul i64 %room, 2
  %next = add i64 %twice, 4
  %bytes = mul i64 %next, %size
  %old = load ptr, ptr %vec
  %new = call ptr @realloc(ptr %old, i64 %bytes)
  %full = icmp eq ptr %new, null
  br i1 %full, label %stop, label %keep
stop:
  call void @abort() noreturn
  unreachable
keep:
  store ptr %new, ptr %vec
  store i64 %next, ptr %room.at
  br label %done
done:
  ret void
}
