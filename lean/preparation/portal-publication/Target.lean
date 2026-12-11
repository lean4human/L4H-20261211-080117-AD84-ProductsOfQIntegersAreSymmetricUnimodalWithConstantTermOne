import Mathlib

open Polynomial

/-- The $q$-integer $[m]_q = 1 + q + \cdots + q^{m-1}$ (note.tex §2). -/
noncomputable def qint (m : ℕ) : ℤ[X] := ∑ i ∈ Finset.range m, X ^ i

/-- Lemma (products): every finite product of $[m]_q$ with $m \ge 1$ has nonnegative
coefficients, is symmetric ($a_i = a_{d-i}$), unimodal in the source's form for symmetric
sequences ($a_i \le a_j$ whenever $i \le j$, $i + j \le d$), and has coefficient one at $q^0$;
here $d$ is the degree. -/
def wishpool_target_prop : Prop :=
  ∀ ms : List ℕ, (∀ m ∈ ms, 1 ≤ m) →
    let f : ℤ[X] := (ms.map qint).prod
    (∀ i : ℕ, 0 ≤ f.coeff i) ∧
    (∀ i : ℕ, i ≤ f.natDegree → f.coeff i = f.coeff (f.natDegree - i)) ∧
    (∀ i j : ℕ, i ≤ j → i + j ≤ f.natDegree → f.coeff i ≤ f.coeff j) ∧
    f.coeff 0 = 1
