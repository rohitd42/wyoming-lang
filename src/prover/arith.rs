//! Linear arithmetic by the simplex method. Not trusted: a contradiction comes with
//! the factors that show it, and the kernel adds them up again.

use crate::logic::add_work;
use std::cmp::Ordering;

/// A fraction in lowest terms with a positive denominator.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Fraction(pub i128, pub i128);

const ZERO: Fraction = Fraction(0, 1);

fn gcd(a: i128, b: i128) -> i128 {
    if b == 0 { a.abs() } else { gcd(b, a % b) }
}

/// Every operation gives up when numbers get too large.
impl Fraction {
    fn new(n: i128, d: i128) -> Option<Fraction> {
        let g = gcd(n, d) * d.signum();
        Some(Fraction(n / g, d / g))
    }
    fn add(self, o: Fraction) -> Option<Fraction> {
        Fraction::new(self.0.checked_mul(o.1)?.checked_add(o.0.checked_mul(self.1)?)?, self.1.checked_mul(o.1)?)
    }
    fn mul(self, o: Fraction) -> Option<Fraction> {
        Fraction::new(self.0.checked_mul(o.0)?, self.1.checked_mul(o.1)?)
    }
    fn neg(self) -> Fraction {
        Fraction(-self.0, self.1)
    }
    fn invert(self) -> Option<Fraction> {
        Fraction::new(self.1, self.0)
    }
    fn compare(self, o: Fraction) -> Option<Ordering> {
        Some(self.0.checked_mul(o.1)?.cmp(&o.0.checked_mul(self.1)?))
    }
    pub fn floor(self) -> i128 {
        self.0.div_euclid(self.1)
    }
    pub fn is_whole(self) -> bool {
        self.1 == 1
    }
}

/// `sum + constant >= 0`, or `= 0`. Variables are numbered from zero.
#[derive(Clone, Debug)]
pub struct Row {
    pub sum: Vec<(usize, i128)>,
    pub constant: i128,
    pub equation: bool,
}

pub enum Answer {
    /// Factors for some of the rows. Together these give a negative number that would
    /// have to be zero or more.
    Contradiction(Vec<(usize, i128)>),
    /// Values for the variables.
    Possible(Vec<Fraction>),
    GaveUp,
}

const MAX_PIVOTS: usize = 400;

/// Like `solve_exactly`, but when the numbers get too big it tries again without the
/// rows that have big factors.
pub fn solve(rows: &[Row], variables: usize) -> Answer {
    let mut answer = solve_exactly(rows, variables);
    for limit in [1 << 40, 1 << 10] {
        if !matches!(answer, Answer::GaveUp) {
            break;
        }
        let kept: Vec<usize> = (0..rows.len()).filter(|i| rows[*i].sum.iter().all(|(_, c)| c.abs() <= limit)).collect();
        let some: Vec<Row> = kept.iter().map(|i| rows[*i].clone()).collect();
        answer = match solve_exactly(&some, variables) {
            Answer::Contradiction(factors) => Answer::Contradiction(factors.into_iter().map(|(i, f)| (kept[i], f)).collect()),
            other => other,
        };
    }
    answer
}

fn solve_exactly(rows: &[Row], variables: usize) -> Answer {
    Simplex::new(rows, variables).run().unwrap_or(Answer::GaveUp)
}

/// Each row's sum is a variable of its own, with a lower bound, and an upper bound if
/// it is an equation. The table expresses the basic variables by the others.
struct Simplex<'a> {
    rows: &'a [Row],
    variables: usize,
    table: Vec<Vec<Fraction>>,
    /// Variable of each table row and column. Sums come after the real variables.
    basic: Vec<usize>,
    others: Vec<usize>,
    values: Vec<Fraction>,
}

impl Simplex<'_> {
    fn new(rows: &[Row], variables: usize) -> Simplex<'_> {
        let mut table = vec![vec![ZERO; variables]; rows.len()];
        for (r, row) in rows.iter().enumerate() {
            for (x, c) in &row.sum {
                table[r][*x] = Fraction(*c, 1);
            }
        }
        let values = vec![ZERO; variables + rows.len()];
        let basic = (0..rows.len()).map(|r| variables + r).collect();
        Simplex { rows, variables, table, basic, others: (0..variables).collect(), values }
    }

    /// The bound of a sum, and whether it holds from both sides.
    fn bound(&self, x: usize) -> Option<(Fraction, bool)> {
        let r = &self.rows[x.checked_sub(self.variables)?];
        Some((Fraction(-r.constant, 1), r.equation))
    }

    fn run(mut self) -> Option<Answer> {
        for _ in 0..MAX_PIVOTS {
            // The smallest numbers first, so that this cannot go in circles.
            let mut wrong: Option<(usize, Fraction, bool)> = None;
            for (r, &x) in self.basic.iter().enumerate() {
                let Some((b, both)) = self.bound(x) else { continue };
                let order = self.values[x].compare(b)?;
                if (order == Ordering::Less || both && order == Ordering::Greater) && wrong.is_none_or(|(w, ..)| x < self.basic[w]) {
                    wrong = Some((r, b, order == Ordering::Less));
                }
            }
            let Some((r, target, raise)) = wrong else {
                self.values.truncate(self.variables);
                return Some(Answer::Possible(self.values));
            };
            let mut column: Option<usize> = None;
            for (c, &x) in self.others.iter().enumerate() {
                let factor = self.table[r][c];
                if factor == ZERO {
                    continue;
                }
                let up = (factor.0 > 0) == raise;
                // Sums that are not basic sit at their bound, and can only go up.
                let free = self.bound(x).is_none_or(|(_, both)| up && !both);
                if free && column.is_none_or(|w| x < self.others[w]) {
                    column = Some(c);
                }
            }
            let Some(c) = column else { return self.explain(r, raise) };
            add_work((self.basic.len() * self.others.len()) as u64 / 8);
            self.pivot(r, c, target)?;
        }
        None
    }

    fn explain(&self, r: usize, raise: bool) -> Option<Answer> {
        let sign = if raise { Fraction(1, 1) } else { Fraction(-1, 1) };
        let mut factors = vec![(self.basic[r] - self.variables, sign)];
        for (c, &x) in self.others.iter().enumerate() {
            if self.table[r][c] != ZERO {
                factors.push((x - self.variables, self.table[r][c].mul(sign)?.neg()));
            }
        }
        let mut common: i128 = 1;
        for (_, f) in &factors {
            common = (common / gcd(common, f.1)).checked_mul(f.1)?;
        }
        let whole = factors.into_iter().map(|(i, f)| Some((i, f.0.checked_mul(common / f.1)?)));
        Some(Answer::Contradiction(whole.collect::<Option<_>>()?))
    }

    /// Swaps a basic variable with another one, and gives the former a new value.
    fn pivot(&mut self, r: usize, c: usize, target: Fraction) -> Option<()> {
        let (leaving, entering) = (self.basic[r], self.others[c]);
        let inverse = self.table[r][c].invert()?;
        let step = target.add(self.values[leaving].neg())?.mul(inverse)?;
        self.values[leaving] = target;
        self.values[entering] = self.values[entering].add(step)?;
        for (i, &x) in self.basic.iter().enumerate() {
            if i != r {
                self.values[x] = self.values[x].add(self.table[i][c].mul(step)?)?;
            }
        }
        for (j, f) in self.table[r].iter_mut().enumerate() {
            *f = if j == c { inverse } else { f.mul(inverse)?.neg() };
        }
        let solved = self.table[r].clone();
        for (i, row) in self.table.iter_mut().enumerate() {
            let factor = row[c];
            if i == r || factor == ZERO {
                continue;
            }
            for (j, f) in row.iter_mut().enumerate() {
                let more = solved[j].mul(factor)?;
                *f = if j == c { more } else { f.add(more)? };
            }
        }
        self.basic[r] = entering;
        self.others[c] = leaving;
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::random::Random;

    /// Answers on random systems have to be right, whichever they are.
    #[test]
    fn answers_can_be_checked() {
        let r = &mut Random::new(7);
        let (mut no, mut yes) = (0, 0);
        for _ in 0..3000 {
            let n = 1 + r.below(4);
            let rows: Vec<Row> = (0..1 + r.below(7))
                .map(|_| Row {
                    sum: (0..n).map(|x| (x, r.below(7) as i128 - 3)).collect(),
                    constant: r.below(11) as i128 - 6,
                    equation: r.below(4) == 0,
                })
                .collect();
            match solve(&rows, n) {
                Answer::Contradiction(factors) => {
                    let mut sum = vec![0; n];
                    let mut constant = 0;
                    for (i, f) in factors {
                        assert!(f >= 0 || rows[i].equation, "{rows:?}");
                        rows[i].sum.iter().for_each(|(x, c)| sum[*x] += c * f);
                        constant += rows[i].constant * f;
                    }
                    assert!(sum.iter().all(|c| *c == 0) && constant < 0, "{rows:?}");
                    no += 1;
                }
                Answer::Possible(values) => {
                    for row in &rows {
                        let start = Fraction(row.constant, 1);
                        let v = row.sum.iter().fold(start, |v, (x, c)| v.add(values[*x].mul(Fraction(*c, 1)).unwrap()).unwrap());
                        assert!(v.0 == 0 || v.0 > 0 && !row.equation, "{rows:?}");
                    }
                    yes += 1;
                }
                Answer::GaveUp => panic!("{rows:?}"),
            }
        }
        assert!(no > 300 && yes > 300, "{no} and {yes}");
    }
}
