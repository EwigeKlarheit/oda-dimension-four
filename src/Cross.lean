import Quotes

/-! Crossing vertices pay the full charge three; a lifted support
interval based at any middle vertex pays at least 3/2. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Unique
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} [Nonempty V]
  {S : Smooth V I} {j : I} {z : L4} {u : R4 →ₗ[ℝ] ℝ} {p : L4 →+ ℤ}
  {a b E x : ℝ} {v : V} (H : S.Unique z j)
include H

theorem cross (hx : 0 < x) (hv : S.level j v = 0)
    (Q : S.Quote z v (u + a • S.normal j) E)
    (T : S.Quote z v (u + x • extend p + b • S.normal j) (E+x))
    (h₀ : (u + a • S.normal j) (embed (S.step v j)) = 0)
    (h₁ : (u + x • extend p + b • S.normal j) (embed (S.step v j)) = 0) :
    3*x ≤ E := by
  let t := p (S.step v j)
  let A := S.speed v p
  let R := S.speed v (S.row j)
  let B := fun i => A i + t*R i
  let X := coord embed S.step v (u + a • S.normal j)
  let W := coord embed S.step v (u + x • extend p + b • S.normal j)
  have hi := (S.level_zero _ _).mp hv
  have ht : b-a = x*(t:ℝ) := by
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      S.at_step _ _ hi,extend_at] at h₀ h₁
    unfold t
    linarith
  have he (i) : W i = X i + x*(B i:ℝ) := by
    dsimp only [W,X,B,A,R]
    rw [Int.cast_add,Int.cast_mul,S.speed_eval,S.speed_eval]
    simp only [coord,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,normal]
    rw [show b = x*(t:ℝ)+a by linarith]
    ring
  have hb : ∑ i, S.D z i*B i = 1 := by
    have h : value (S.D z) W = value (S.D z) X + x*((∑ i, S.D z i*B i:ℤ):ℝ) := by
      rw [value,value,Int.cast_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [he,Int.cast_mul]
      ring
    rw [show value (S.D z) W = E+x from T.cost,show value (S.D z) X = E from Q.cost] at h
    exact_mod_cast (show ((∑ i, S.D z i*B i:ℤ):ℝ) = 1 by
      apply mul_left_cancel₀ hx.ne'
      linarith)
  have hB (i) : 3 ≤ S.D z i ∨ B i = 0 := by
    by_cases hi' : i = j
    · subst i
      have h : S.row j (S.step v j) = -1 := by rw [step,if_pos hi,S.dual _ _ hi]
      right
      simp only [B,A,R,t,speed,h]
      ring
    exact Or.inl (H.other i hi')
  exact (pay3 H.deep hB Q.nn T.nn hx.le he hb).trans Q.cost.le

theorem middle_payment (hx : 0 < x) (hv : S.level j v = 1)
    (hp : extend p (Y z v) = 1)
    (Q : S.Quote z v (u + a • S.normal j) E)
    (T : S.Quote z v (u + x • extend p + b • S.normal j) (E+x)) :
    3*x ≤ 2*E := by
  let A := S.speed v p
  let R := S.speed v (S.row j)
  let X := coord embed S.step v (u + a • S.normal j)
  let W := coord embed S.step v (u + x • extend p + b • S.normal j)
  have he (i) : W i = X i + x*(A i:ℝ) + (b-a)*(R i:ℝ) := by
    dsimp only [W,X,A,R]
    rw [S.speed_eval,S.speed_eval]
    simp only [coord,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,normal]
    ring
  have h₀ : ∑ i, S.D z i * R i = 0 := by
    have h : ((∑ i, S.D z i * R i:ℤ):ℝ) = S.normal j (Y z v) := S.price_speed _ _ _
    rw [H.level_eval,hv] at h
    norm_num at h
    exact_mod_cast h
  have h₁ : ∑ i, S.D z i * A i = 1 := by
    have h : ((∑ i, S.D z i * A i:ℤ):ℝ) = extend p (Y z v) := S.price_speed _ _ _
    exact_mod_cast h.trans hp
  have hB (i) : 3 ≤ S.D z i ∨ A i = 0 ∧ R i = 0 := by
    by_cases hi' : i = j
    · subst i
      simp [A,R,speed,S.no_step j v hv]
    exact Or.inl (H.other i hi')
  rw [← Q.cost]
  exact lifted_debit H.deep hB Q.nn T.nn (S.slope_bound v hv) hx he h₁ h₀

theorem ride_cases (hx : 0 < x) (hr : S.Ride z j u p E x) :
    3*x ≤ E ∨ ∃ (v : V) (a b : ℝ), S.level j v = 1 ∧ extend p (Y z v) = 1 ∧
      S.Quote z v (u + a • S.normal j) E ∧
      S.Quote z v (u + x • extend p + b • S.normal j) (E+x) := by
  obtain ⟨w,c,d,h₀,h₁,h₂,h₃⟩ := hr
  have h₄ : (u + x • extend p) (S.Z z j w) = E+x := by simp [h₀,h₁]
  have Q := H.quotes w c h₀ h₂
  have T := H.quotes w d h₄ h₃
  rcases w.property with h|⟨h,_⟩
  · rw [S.at_middle w z h] at h₁
    exact Or.inr ⟨w.val,c,d,h,h₁,Q,T⟩
  left
  apply H.cross hx h Q T
  · have h' : (u + c • S.normal j) (S.Z z j w) = E := by simp [h₀,H.Z_zero]
    rw [Z,map_add,map_smul,smul_eq_mul,Q.hit] at h'
    linarith
  · have h' : (u + x • extend p + d • S.normal j) (S.Z z j w) = E+x := by
      rw [LinearMap.add_apply,LinearMap.smul_apply,H.Z_zero,smul_zero,add_zero,h₄]
    rw [Z,map_add,map_smul,smul_eq_mul,T.hit] at h'
    linarith

end Oda.Concrete.Smooth.Unique
