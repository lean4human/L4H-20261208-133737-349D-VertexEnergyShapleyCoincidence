import Target

open Finset Matrix ArizmendiCoincidence
open scoped BigOperators MatrixOrder

private abbrev cutGraph {V : Type} (b : V → Bool) : SimpleGraph V :=
  (⊤ : SimpleGraph Bool).comap b

private noncomputable abbrev cutAdj {V : Type} (b : V → Bool) : Matrix V V ℝ :=
  @SimpleGraph.adjMatrix ℝ V (cutGraph b)
    (fun i j => Classical.propDecidable ((cutGraph b).Adj i j)) _ _

private noncomputable abbrev sideSize {V : Type} [Fintype V] (b : V → Bool) (side : Bool) : ℝ :=
  ((univ.filter fun v => b v = side).card : ℝ)

/- The square, cube and trace computations follow the complete-bipartite
   matrix identities from TrureTuring's ArizmendiEnergyGameShapleyRefutation. -/
private theorem cut_square {V : Type} [Fintype V] (b : V → Bool) (i j : V) :
    (cutAdj b * cutAdj b) i j =
      if b i = b j then sideSize b (!b i) else 0 := by
  classical
  have entry (x : V) : cutAdj b i x * cutAdj b x j =
      if b i = b j then (if b x = !b i then (1 : ℝ) else 0) else 0 := by
    cases hi : b i <;> cases hj : b j <;> cases hx : b x <;>
      norm_num [cutAdj, cutGraph, SimpleGraph.adjMatrix, SimpleGraph.comap, hi, hj, hx]
  rw [Matrix.mul_apply]
  simp_rw [entry]
  cases hi : b i <;> cases hj : b j
  · simp [Finset.sum_boole]
  · simp
  · simp
  · simp [Finset.sum_boole]

private theorem cut_cube {V : Type} [Fintype V] (b : V → Bool) :
    cutAdj b * cutAdj b * cutAdj b = (sideSize b false * sideSize b true) • cutAdj b := by
  classical
  ext i j
  have entry (x : V) : (cutAdj b * cutAdj b) i x * cutAdj b x j =
      if b i = b j then 0 else (if b x = b i then sideSize b (!b i) else 0) := by
    rw [cut_square]
    cases hi : b i <;> cases hj : b j <;> cases hx : b x <;>
      norm_num [cutAdj, cutGraph, SimpleGraph.adjMatrix, SimpleGraph.comap, hi, hj, hx]
  rw [Matrix.mul_apply]
  simp_rw [entry]
  cases hi : b i <;> cases hj : b j <;>
    simp [hi, hj, cutAdj, cutGraph, SimpleGraph.adjMatrix, SimpleGraph.comap,
      ← Finset.sum_filter, Finset.sum_const, Matrix.smul_apply]
  all_goals ring

private theorem cut_trace {V : Type} [Fintype V] (b : V → Bool) :
    (cutAdj b * cutAdj b).trace = 2 * (sideSize b false * sideSize b true) := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, cut_square, ite_true]
  have entries (i : V) : sideSize b (!b i) =
      if b i = false then sideSize b true else sideSize b false := by
    cases b i <;> simp
  simp_rw [entries]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have complement : (univ.filter fun i => ¬ b i = false) =
      (univ.filter fun i => b i = true) := by
    ext i
    cases h : b i <;> simp [h]
  rw [complement]
  ring

/-- The positive semidefinite square root can be read off from the cubic
identity. The zero-product case includes the empty coalition. -/
private theorem cut_abs {V : Type} [Fintype V] [DecidableEq V] (b : V → Bool) :
    absAdj (cutGraph b) =
      (Real.sqrt (sideSize b false * sideSize b true))⁻¹ • (cutAdj b * cutAdj b) := by
  classical
  let A := cutAdj b
  let c := sideSize b false * sideSize b true
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hstar : Aᴴ = A := by
    let _ : DecidableRel (cutGraph b).Adj :=
      fun i j => Classical.propDecidable ((cutGraph b).Adj i j)
    exact ((cutGraph b).isHermitian_adjMatrix ℝ).eq
  have hpos : (A * A).PosSemidef := by
    simpa only [hstar] using posSemidef_conjTranspose_mul_self A
  have hq : (A * A) * (A * A) = c • (A * A) := by
    rw [← mul_assoc, show A * A * A = c • A from cut_cube b, smul_mul_assoc]
  change CFC.sqrt (Aᴴ * A) = (Real.sqrt c)⁻¹ • (A * A)
  rw [hstar]
  obtain hc0 | hc0 := eq_or_lt_of_le hc
  · have hzero : A * A = 0 := by
      rw [← CFC.sqrt_mul_self _ hpos.nonneg, hq, ← hc0, zero_smul, CFC.sqrt_zero]
    rw [hzero, CFC.sqrt_zero, smul_zero]
  · refine CFC.sqrt_unique ?_ (hpos.smul (by positivity : 0 ≤ (Real.sqrt c)⁻¹)).nonneg
    rw [smul_mul_assoc, mul_smul_comm, hq, smul_smul, smul_smul]
    have hs : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc0)
    have coef : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * c = 1 := by
      field_simp
      nlinarith [Real.sq_sqrt hc]
    rw [coef, one_smul]

private theorem cut_energy {V : Type} [Fintype V] [DecidableEq V] (b : V → Bool) :
    (absAdj (cutGraph b)).trace = 2 * Real.sqrt (sideSize b false * sideSize b true) := by
  classical
  rw [cut_abs, Matrix.trace_smul, cut_trace, smul_eq_mul]
  let c := sideSize b false * sideSize b true
  change (Real.sqrt c)⁻¹ * (2 * c) = 2 * Real.sqrt c
  have hc : 0 ≤ c := by dsimp [c]; positivity
  obtain hc0 | hc0 := eq_or_lt_of_le hc
  · simp [← hc0]
  · have hs : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc0)
    field_simp
    nlinarith [Real.sq_sqrt hc]

private theorem worth_cut {V : Type} [Fintype V] [DecidableEq V]
    (b : V → Bool) (S : Finset V) :
    worth (cutGraph b) S =
      2 * Real.sqrt (((S.filter fun v => b v = false).card : ℝ) *
        ((S.filter fun v => b v = true).card : ℝ)) := by
  classical
  change (absAdj (cutGraph (fun v : (S : Set V) => b v.val))).trace = _
  rw [cut_energy]
  have hcount (side : Bool) :
      (univ.filter fun v : (S : Set V) => b v.val = side).card =
        (S.filter fun v => b v = side).card := by
    change (S.attach.filter fun v => b v.val = side).card = _
    rw [Finset.filter_attach (fun v : V => b v = side) S, Finset.card_map, Finset.card_attach]
  simp only [sideSize, hcount]

private def p3Side (i : Fin 3) : Bool := decide (i = 1)

private abbrev p3 : SimpleGraph (Fin 3) := cutGraph p3Side

private theorem p3_vertex_energy (i : Fin 3) :
    vertexEnergy p3 i = if i = 1 then Real.sqrt 2 else 1 / Real.sqrt 2 := by
  classical
  have hEnds : (univ.filter fun v : Fin 3 => p3Side v = false).card = 2 := by decide
  have hMiddle : (univ.filter fun v : Fin 3 => p3Side v = true).card = 1 := by decide
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  unfold vertexEnergy
  rw [cut_abs, Matrix.smul_apply, cut_square, ite_eq_left (by rfl)]
  have hCounts (j : Fin 3) : (univ.filter fun v => p3Side v = !p3Side j).card =
      if j = 1 then 2 else 1 := by
    revert j
    decide
  simp only [sideSize, hEnds, hMiddle, hCounts, Nat.cast_ite, Nat.cast_ofNat,
    Nat.cast_one, smul_eq_mul, mul_one]
  split
  · field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · rw [one_div, mul_one]

private theorem p3_worth (S : Finset (Fin 3)) :
    worth p3 S =
      if 1 ∈ S then
        if 0 ∈ S ∧ 2 ∈ S then 2 * Real.sqrt 2
        else if 0 ∈ S ∨ 2 ∈ S then 2 else 0
      else 0 := by
  have hproduct (T : Finset (Fin 3)) :
      (T.filter fun v => p3Side v = false).card * (T.filter fun v => p3Side v = true).card =
        if 1 ∈ T then
          if 0 ∈ T ∧ 2 ∈ T then 2
          else if 0 ∈ T ∨ 2 ∈ T then 1 else 0
        else 0 := by
    revert T
    decide
  rw [worth_cut, ← Nat.cast_mul, hproduct]
  split
  · split
    · norm_num
    · split <;> norm_num
  · norm_num

private theorem p3_shapley (i : Fin 3) :
    shapley (worth p3) i =
      if i = 1 then (2 + 2 * Real.sqrt 2) / 3 else (2 * Real.sqrt 2 - 1) / 3 := by
  have h₀ : (univ.erase (0 : Fin 3)).powerset = {∅, {1}, {2}, {1, 2}} := by decide
  have h₁ : (univ.erase (1 : Fin 3)).powerset = {∅, {0}, {2}, {0, 2}} := by decide
  have h₂ : (univ.erase (2 : Fin 3)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  unfold shapley
  fin_cases i
  all_goals
    first | rw [show (⟨0, _⟩ : Fin 3) = 0 from rfl, h₀]
          | rw [show (⟨1, _⟩ : Fin 3) = 1 from rfl, h₁]
          | rw [show (⟨2, _⟩ : Fin 3) = 2 from rfl, h₂]
    simp (discharger := decide) [p3_worth, Nat.factorial, Finset.sum_insert, Finset.card_insert_of_notMem]
    ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have equal := h 3 p3 1
  rw [p3_vertex_energy, p3_shapley] at equal
  simp only [ite_true] at equal
  have hs : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith
