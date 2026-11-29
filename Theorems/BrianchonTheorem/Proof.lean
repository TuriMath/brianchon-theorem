import Mathlib
import Theorems.BrianchonTheorem.A
import Theorems.BrianchonTheorem.B
import Theorems.BrianchonTheorem.Equiv

/-!
# Brianchon's theorem: proof (Euler)

We prove statement B (matrix form) and transport it to A with `equiv`.

Idea (dual Pascal). With `ℓᵢ = M pᵢ` the tangent covectors and `N = adj M`, the six covectors lie
on the dual conic `ℓᵀ N ℓ = 0`. The vertices are `Pᵢ ∥ ℓᵢ × ℓᵢ₊₁`. The concurrency determinant of
the diagonals equals `- det R`, where `R` is the `6×6` matrix of quadratic monomials
`(x², y², z², yz, xz, xy)` of the six covectors (a polynomial identity, checked by `ring`);
and `det R = 0` because the coefficient vector of `N` is a nonzero null vector of `R`.
Distinctness of opposite vertices: three distinct points of a nondegenerate conic are never
collinear (`three_not_coplanar`).

Mathlib facts used: `Matrix.adjugate` (`mul_adjugate`, `adjugate_mul`, `adjugate_transpose`),
`Matrix.exists_mulVec_eq_zero_iff`, `Matrix.det_succ_row_zero`, `Matrix.det_fin_three`.
-/

namespace TuriMath.BrianchonTheorem.Proof

open Matrix

abbrev V := Fin 3 → ℝ

/-- Cross product on `ℝ³`. -/
def cr (u v : V) : V := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma cr_dot_left (u v : V) : cr u v ⬝ᵥ u = 0 := by
  simp [cr, dotProduct, Fin.sum_univ_three]; ring

lemma cr_dot_right (u v : V) : cr u v ⬝ᵥ v = 0 := by
  simp [cr, dotProduct, Fin.sum_univ_three]; ring

lemma cr_smul_left (c : ℝ) (u v : V) : cr (c • u) v = c • cr u v := by
  ext i; fin_cases i <;> simp [cr] <;> ring

lemma cr_smul_right (c : ℝ) (u v : V) : cr u (c • v) = c • cr u v := by
  ext i; fin_cases i <;> simp [cr] <;> ring

lemma cr_comm (u v : V) : cr v u = - cr u v := by
  ext i; fin_cases i <;> simp [cr] <;> ring

@[simp] lemma cr_self (u : V) : cr u u = 0 := by
  ext i; fin_cases i <;> simp [cr] <;> ring

@[simp] lemma cr_zero_right (u : V) : cr u 0 = 0 := by
  ext i; fin_cases i <;> simp [cr]

lemma cr_cr_right (a b c : V) : cr a (cr b c) = (a ⬝ᵥ c) • b - (a ⬝ᵥ b) • c := by
  ext i; fin_cases i <;> simp [cr, dotProduct, Fin.sum_univ_three] <;> ring

lemma cr_cr_left (a b c : V) : cr (cr a b) c = (a ⬝ᵥ c) • b - (b ⬝ᵥ c) • a := by
  ext i; fin_cases i <;> simp [cr, dotProduct, Fin.sum_univ_three] <;> ring

lemma lagrange (x n : V) : (n ⬝ᵥ n) • x = (x ⬝ᵥ n) • n + cr n (cr x n) := by
  ext i; fin_cases i <;> simp [cr, dotProduct, Fin.sum_univ_three] <;> ring

lemma par_of_cross_zero {v n : V} (hn : n ≠ 0) (h : cr v n = 0) : ∃ c : ℝ, v = c • n := by
  have hnn : n ⬝ᵥ n ≠ 0 := fun h' => hn (dotProduct_self_eq_zero.mp h')
  refine ⟨(v ⬝ᵥ n) / (n ⬝ᵥ n), ?_⟩
  have := lagrange v n
  rw [h, cr_zero_right, add_zero] at this
  rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hnn, one_smul]

lemma ortho_eq {u w v : V} (h : cr u w ≠ 0) (hu : v ⬝ᵥ u = 0) (hw : v ⬝ᵥ w = 0) :
    ∃ c : ℝ, v = c • cr u w := by
  apply par_of_cross_zero h
  rw [cr_cr_right, hu, hw]; simp

lemma span_of_dot {u w x : V} (h : cr u w ≠ 0) (hx : x ⬝ᵥ cr u w = 0) :
    ∃ s t : ℝ, x = s • u + t • w := by
  set n := cr u w with hn
  have hnn : n ⬝ᵥ n ≠ 0 := fun h' => h (dotProduct_self_eq_zero.mp h')
  have e := lagrange x n
  rw [hx, zero_smul, zero_add, hn, cr_cr_left] at e
  generalize cr x n = y at e
  have e2 : x = (n ⬝ᵥ n)⁻¹ • ((u ⬝ᵥ y) • w - (w ⬝ᵥ y) • u) := by
    rw [← e, smul_smul, inv_mul_cancel₀ hnn, one_smul]
  refine ⟨-(w ⬝ᵥ y) / (n ⬝ᵥ n), (u ⬝ᵥ y) / (n ⬝ᵥ n), ?_⟩
  rw [e2, smul_sub, smul_smul, smul_smul]
  ext i; simp [div_eq_inv_mul]; ring

/-- Three distinct points of a nondegenerate conic `aᵀNa = 0` are never collinear. -/
lemma three_not_coplanar {N : Matrix (Fin 3) (Fin 3) ℝ} (hNs : N.IsSymm)
    (hNi : ∀ x, N *ᵥ x = 0 → x = 0) {a b c v : V}
    (hab : cr a b ≠ 0) (hac : cr a c ≠ 0) (hbc : cr b c ≠ 0)
    (ha : a ⬝ᵥ (N *ᵥ a) = 0) (hb : b ⬝ᵥ (N *ᵥ b) = 0) (hc : c ⬝ᵥ (N *ᵥ c) = 0)
    (hv : v ≠ 0) (hva : v ⬝ᵥ a = 0) (hvb : v ⬝ᵥ b = 0) (hvc : v ⬝ᵥ c = 0) : False := by
  obtain ⟨l, hl⟩ := ortho_eq hab hva hvb
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl; exact hv hl
  have hc' : c ⬝ᵥ cr a b = 0 := by
    rw [dotProduct_comm]
    have := hvc; rw [hl, smul_dotProduct, smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left hl0
  obtain ⟨s, t, hct⟩ := span_of_dot hab hc'
  have hs : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hct
    apply hbc; rw [hct, cr_smul_right]; simp
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hct
    apply hac; rw [hct, cr_smul_right]; simp
  have hsym : ∀ x y : V, x ⬝ᵥ (N *ᵥ y) = y ⬝ᵥ (N *ᵥ x) := fun x y => symm_dot hNs y x
  have hq : a ⬝ᵥ (N *ᵥ b) = 0 := by
    rw [hct] at hc
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, ha, hb] at hc
    rw [hsym b a] at hc
    have : (2 * s * t) * (a ⬝ᵥ (N *ᵥ b)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exfalso; have : (2 : ℝ) * s * t ≠ 0 := by positivity
      exact this h
    · exact h
  have hNa1 : (N *ᵥ a) ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact ha
  have hNa2 : (N *ᵥ a) ⬝ᵥ b = 0 := by rw [dotProduct_comm, hsym b a]; exact hq
  have hNb1 : (N *ᵥ b) ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hq
  have hNb2 : (N *ᵥ b) ⬝ᵥ b = 0 := by rw [dotProduct_comm]; exact hb
  obtain ⟨m1, hm1⟩ := ortho_eq hab hNa1 hNa2
  obtain ⟨m2, hm2⟩ := ortho_eq hab hNb1 hNb2
  have hz : N *ᵥ (m2 • a - m1 • b) = 0 := by
    rw [mulVec_sub, mulVec_smul, mulVec_smul, hm1, hm2, smul_smul, smul_smul, mul_comm, sub_self]
  have h0 := hNi _ hz
  by_cases hm2z : m2 = 0
  · have : b = 0 := hNi b (by rw [hm2, hm2z, zero_smul])
    apply hab; rw [this]; simp
  · have : a = m2⁻¹ • (m1 • b) := by
      have : m2 • a = m1 • b := sub_eq_zero.mp h0
      rw [← this, smul_smul, inv_mul_cancel₀ hm2z, one_smul]
    apply hab; rw [this, cr_smul_left, cr_smul_left]; simp

/-- The `6×6` matrix of quadratic monomials `(x², y², z², yz, xz, xy)` of the six covectors. -/
def R (l : Fin 6 → V) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun k => ![l k 0 * l k 0, l k 1 * l k 1, l k 2 * l k 2, l k 1 * l k 2,
    l k 0 * l k 2, l k 0 * l k 1]

/-- The diagonal-line covector `Pᵢ Pᵢ₊₃`, up to the scalars, in terms of the covectors `ℓ`. -/
def row (l : Fin 6 → V) (i : Fin 6) : V :=
  cr (cr (l i) (l (i + 1))) (cr (l (i + 3)) (l (i + 3 + 1)))

/-- The matrix whose rows are the three diagonal covectors. -/
def Dm (l : Fin 6 → V) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![row l 0, row l 1, row l 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The polynomial identity at the heart of Pascal/Brianchon. -/
theorem det_Dm (l : Fin 6 → V) : (Dm l).det = - (R l).det := by
  simp (config := {maxSteps := 100000000}) [Dm, row, R, cr, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Fin.succAbove]
  ring

lemma det_Dm_zero {N : Matrix (Fin 3) (Fin 3) ℝ} (hNs : N.IsSymm)
    (hNi : ∀ x, N *ᵥ x = 0 → x = 0) (l : Fin 6 → V) (hl : ∀ k, l k ⬝ᵥ (N *ᵥ l k) = 0) :
    (Dm l).det = 0 := by
  have h10 : N 1 0 = N 0 1 := hNs.apply 0 1
  have h20 : N 2 0 = N 0 2 := hNs.apply 0 2
  have h21 : N 2 1 = N 1 2 := hNs.apply 1 2
  set n : Fin 6 → ℝ := ![N 0 0, N 1 1, N 2 2, 2 * N 1 2, 2 * N 0 2, 2 * N 0 1] with hn
  have hRn : R l *ᵥ n = 0 := by
    ext k
    have hk := hl k
    simp only [dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21] at hk
    simp [R, hn, mulVec, dotProduct, Fin.sum_univ_succ]
    linear_combination hk
  have hn0 : n ≠ 0 := by
    intro h
    have e0 : N 0 0 = 0 := congrFun h 0
    have e1 : N 1 1 = 0 := congrFun h 1
    have e2 : N 2 2 = 0 := congrFun h 2
    have e3 : N 1 2 = 0 := by have := congrFun h 3; simp [hn] at this; exact this
    have e4 : N 0 2 = 0 := by have := congrFun h 4; simp [hn] at this; exact this
    have e5 : N 0 1 = 0 := by have := congrFun h 5; simp [hn] at this; exact this
    have hz : N *ᵥ (Pi.single 0 1 : V) = 0 := by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply,
        e0, e1, e2, e3, e4, e5, h10, h20, h21]
    have := congrFun (hNi _ hz) 0
    simp at this
  have hdet : (R l).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨n, hn0, hRn⟩
  rw [det_Dm, hdet, neg_zero]

/-- Brianchon's theorem, statement B. -/
theorem brianchonB : B.Statement := by
  intro M hs hd p hp hne P hP0 hPl
  set N := M.adjugate with hNdef
  have hMN : ∀ x, N *ᵥ (M *ᵥ x) = M.det • x := by
    intro x; rw [mulVec_mulVec, hNdef, adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hMN' : ∀ x, M *ᵥ (N *ᵥ x) = M.det • x := by
    intro x; rw [mulVec_mulVec, hNdef, mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hNi : ∀ x, N *ᵥ x = 0 → x = 0 := by
    intro x hx
    have := hMN' x
    rw [hx, mulVec_zero] at this
    exact (smul_eq_zero.mp this.symm).resolve_left hd
  have hMi : ∀ x, M *ᵥ x = 0 → x = 0 := by
    intro x hx
    have := hMN x
    rw [hx, mulVec_zero] at this
    exact (smul_eq_zero.mp this.symm).resolve_left hd
  have hNs : N.IsSymm := by
    unfold Matrix.IsSymm; rw [hNdef, adjugate_transpose, hs.eq]
  set ℓ : Fin 6 → V := fun i => M *ᵥ p i with hℓ
  have hℓne : ∀ i, ℓ i ≠ 0 := fun i h => (hp i).1 (hMi _ h)
  have hconic : ∀ i, ℓ i ⬝ᵥ (N *ᵥ ℓ i) = 0 := by
    intro i
    show (M *ᵥ p i) ⬝ᵥ (N *ᵥ (M *ᵥ p i)) = 0
    rw [hMN, dotProduct_smul, dotProduct_comm, (hp i).2, smul_zero]
  have htl : ∀ i x, x ∈ B.tangentLine M (p i) ↔ ℓ i ⬝ᵥ x = 0 := by
    intro i x
    show p i ⬝ᵥ (M *ᵥ x) = 0 ↔ _
    rw [symm_dot hs x (p i), dotProduct_comm]
  have hcr : ∀ i j, i ≠ j → cr (ℓ i) (ℓ j) ≠ 0 := by
    intro i j hij h
    obtain ⟨c, hc⟩ := par_of_cross_zero (hℓne j) h
    have hc0 : c ≠ 0 := by rintro rfl; exact hℓne i (by rw [hc, zero_smul])
    apply hne i j hij
    ext x
    rw [htl i x, htl j x, hc, smul_dotProduct, smul_eq_mul]
    exact ⟨fun h' => (mul_eq_zero.mp h').resolve_left hc0, fun h' => by rw [h', mul_zero]⟩
  have hPl' : ∀ i, P i ⬝ᵥ ℓ i = 0 ∧ P i ⬝ᵥ ℓ (i + 1) = 0 := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [dotProduct_comm]; exact (htl i _).1 (hPl i).1
    · rw [dotProduct_comm]; exact (htl (i + 1) _).1 (hPl i).2
  have hadj : ∀ i : Fin 6, i ≠ i + 1 := by decide
  have hw : ∀ i, cr (ℓ i) (ℓ (i + 1)) ≠ 0 := fun i => hcr i (i + 1) (hadj i)
  have hlam : ∀ i, ∃ c : ℝ, P i = c • cr (ℓ i) (ℓ (i + 1)) :=
    fun i => ortho_eq (hw i) (hPl' i).1 (hPl' i).2
  choose lam hlam using hlam
  have hopp : ∀ i j : Fin 6, i ≠ j → i ≠ j + 1 → cr (P i) (P j) ≠ 0 := by
    intro i j hij hij1 h
    obtain ⟨c, hc⟩ := par_of_cross_zero (hP0 j) h
    have hc0 : c ≠ 0 := by rintro rfl; exact hP0 i (by rw [hc, zero_smul])
    have hPi : P j ⬝ᵥ ℓ i = 0 := by
      have := (hPl' i).1
      rw [hc, smul_dotProduct, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hc0
    exact three_not_coplanar hNs hNi (hw j) (hcr j i (Ne.symm hij))
      (hcr (j + 1) i (Ne.symm hij1))
      (hconic j) (hconic (j + 1)) (hconic i) (hP0 j) (hPl' j).1 (hPl' j).2 hPi
  have hdist : ∀ i j : Fin 6, cr (P i) (P j) ≠ 0 → B.DistinctPts (P i) (P j) := by
    intro i j h ⟨c, hc⟩
    apply h; rw [hc, cr_smul_left]; simp
  have hdet : (Dm ℓ).det = 0 := det_Dm_zero hNs hNi ℓ hconic
  obtain ⟨X, hX0, hX⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have conc : ∀ i : Fin 6, cr (P i) (P (i + 3)) ≠ 0 → row ℓ i ⬝ᵥ X = 0 →
      B.OnLine X (P i) (P (i + 3)) := by
    intro i hm hr
    have e : cr (P i) (P (i + 3)) = (lam i * lam (i + 3)) • row ℓ i := by
      rw [hlam i, hlam (i + 3), cr_smul_left, cr_smul_right, smul_smul]
      rfl
    have : X ⬝ᵥ cr (P i) (P (i + 3)) = 0 := by
      rw [dotProduct_comm, e, smul_dotProduct, hr, smul_zero]
    obtain ⟨a, b, h⟩ := span_of_dot hm this
    exact ⟨a, b, h⟩
  have h0 : row ℓ 0 ⬝ᵥ X = 0 := congrFun hX 0
  have h1 : row ℓ 1 ⬝ᵥ X = 0 := congrFun hX 1
  have h2 : row ℓ 2 ⬝ᵥ X = 0 := congrFun hX 2
  have m0 := hopp 0 3 (by decide) (by decide)
  have m1 := hopp 1 4 (by decide) (by decide)
  have m2 := hopp 2 5 (by decide) (by decide)
  exact ⟨⟨hdist _ _ m0, hdist _ _ m1, hdist _ _ m2⟩, X, hX0, conc 0 m0 h0, conc 1 m1 h1,
    conc 2 m2 h2⟩

end TuriMath.BrianchonTheorem.Proof

namespace TuriMath.BrianchonTheorem

/-- **Brianchon's theorem** (statement A), via the matrix form and `equiv`. -/
theorem main : A.Statement := equiv.mpr Proof.brianchonB

end TuriMath.BrianchonTheorem
