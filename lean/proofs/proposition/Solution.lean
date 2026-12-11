import Target

open Polynomial

private theorem qint_coeff (m i : ℕ) :
    (qint m).coeff i = if i < m then 1 else 0 := by
  simp [qint, coeff_X_pow]

private theorem qint_natDegree {m : ℕ} (hm : 1 ≤ m) :
    (qint m).natDegree = m - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold qint
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [natDegree_X_pow]
    have := Finset.mem_range.mp hi
    omega
  · rw [qint_coeff, ite_eq_left (by omega)]
    norm_num

private theorem reverse_of_coeff_symm (f : ℤ[X])
    (hf : ∀ i, i ≤ f.natDegree → f.coeff i = f.coeff (f.natDegree - i)) :
    f.reverse = f := by
  ext i
  rw [coeff_reverse]
  by_cases hi : i ≤ f.natDegree
  · rw [revAt_le hi, ← hf i hi]
  · rw [revAt_eq_self_of_lt (by omega)]

private theorem qint_reverse {m : ℕ} (hm : 1 ≤ m) : (qint m).reverse = qint m := by
  apply reverse_of_coeff_symm
  rw [qint_natDegree hm]
  intro i hi
  rw [qint_coeff, qint_coeff, ite_eq_left (by omega), ite_eq_left (by omega)]

private def Nice (f : ℤ[X]) : Prop :=
  (∀ i, 0 ≤ f.coeff i) ∧
  (∀ i, i ≤ f.natDegree → f.coeff i = f.coeff (f.natDegree - i)) ∧
  (∀ i j, i ≤ j → i + j ≤ f.natDegree → f.coeff i ≤ f.coeff j) ∧
  f.coeff 0 = 1

private theorem nice_mul_qint {f : ℤ[X]} (hf : Nice f) {m : ℕ} (hm : 1 ≤ m) :
    Nice (f * qint m) := by
  obtain ⟨hn, hs, hu, hc⟩ := hf
  have hq0 : (qint m).coeff 0 = 1 := by rw [qint_coeff, ite_eq_left (by omega)]
  have hfne : f ≠ 0 := by
    intro h
    simp [h] at hc
  have hqne : qint m ≠ 0 := by
    intro h
    simp [h] at hq0
  let g := f * qint m
  have hgDegree : g.natDegree = f.natDegree + (m - 1) := by
    unfold g
    rw [natDegree_mul hfne hqne, qint_natDegree hm]
  have hgConst : g.coeff 0 = 1 := by
    unfold g
    rw [mul_coeff_zero, hc, hq0, mul_one]
  have hgNonneg (i : ℕ) : 0 ≤ g.coeff i := by
    unfold g
    rw [coeff_mul]
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (hn j.1)
    rw [qint_coeff]
    split <;> norm_num
  have hgReverse : g.reverse = g := by
    unfold g
    rw [reverse_mul_of_domain, reverse_of_coeff_symm f hs, qint_reverse hm]
  have hgSymm (i : ℕ) (hi : i ≤ g.natDegree) :
      g.coeff i = g.coeff (g.natDegree - i) := by
    conv_lhs => rw [← hgReverse, coeff_reverse, revAt_le hi]
  have hShift : g * X + f = g + f * X ^ m := by
    have hp := geom_sum_mul (X : ℤ[X]) m
    change qint m * (X - 1) = X ^ m - 1 at hp
    dsimp [g]
    linear_combination f * hp
  have hStep (i : ℕ) (hi : 2 * (i + 1) ≤ g.natDegree) :
      g.coeff i ≤ g.coeff (i + 1) := by
    have h := congrArg (fun p : ℤ[X] => p.coeff (i + 1)) hShift
    simp only [coeff_add, coeff_mul_X, coeff_mul_X_pow'] at h
    rw [hgDegree] at hi
    by_cases hmi : m ≤ i + 1
    · rw [ite_eq_left hmi] at h
      have hle := hu (i + 1 - m) (i + 1) (by omega) (by omega)
      linarith
    · rw [ite_eq_right hmi] at h
      linarith [hn (i + 1)]
  have hRising (j : ℕ) (hj : 2 * j ≤ g.natDegree) :
      ∀ i, i ≤ j → g.coeff i ≤ g.coeff j := by
    induction j with
    | zero =>
      intro i hi
      have hi0 : i = 0 := by omega
      rw [hi0]
    | succ j ih =>
      intro i hi
      by_cases heq : i = j + 1
      · simp [heq]
      · exact (ih (by omega) i (by omega)).trans (hStep j hj)
  refine ⟨hgNonneg, hgSymm, ?_, hgConst⟩
  intro i j hij hSum
  change i + j ≤ g.natDegree at hSum
  by_cases hj : 2 * j ≤ g.natDegree
  · exact hRising j hj i hij
  · rw [hgSymm j (by omega)]
    exact hRising (g.natDegree - j) (by omega) i (by omega)

/-- Finite products of positive-length q-integers are symmetric and unimodal. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro ms hm
  change Nice (ms.map qint).prod
  induction ms with
  | nil =>
    change Nice (1 : ℤ[X])
    refine ⟨?_, ?_, ?_, by simp⟩
    · intro i
      rw [coeff_one]
      split <;> norm_num
    · intro i hi
      have hi0 : i = 0 := by simpa using hi
      simp [hi0]
    · intro i j _ hij
      have hZero : i + j = 0 := by simpa using hij
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      simp [hi0, hj0]
  | cons m ms ih =>
    rw [List.map_cons, List.prod_cons, mul_comm]
    apply nice_mul_qint
    · exact ih (fun x hx => hm x (List.mem_cons_of_mem m hx))
    · exact hm m (by simp)
