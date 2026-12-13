import Cross

/-! Expose a descent/ascent pair in the price-zero tangent face of a
deficient run, provided a run on the other side is present. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} [Nonempty V]
  (S : Smooth V I) {j : I} {z : L4} {u U : R4 →ₗ[ℝ] ℝ} {p : L4 →+ ℤ}
  {a b E x : ℝ} {v : V}

omit [Nonempty V] in
theorem displacement (v : V) (X : R4) (z : L4) (hx : ∀ i, S.normal i X ≤ S.D z i) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧
    ∀ u : R4 →ₗ[ℝ] ℝ, ∑ i, -u (embed (S.step v i))*w i = u (Y z v) - u X := by
  let w := fun i => if S.row i v = S.height i then (S.D z i:ℝ)-S.normal i X else 0
  refine ⟨w,fun i => by dsimp [w]; split; exact sub_nonneg.mpr (hx i); exact le_rfl,?_⟩
  intro u
  rw [← map_sub,expand_row (S.chart z) v u]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : S.row i v = S.height i
  · rw [Y,map_sub,(S.act _ _ _).mpr hi]
    simp [coord,w,hi]
  simp [coord,step,hi]

namespace Unique
variable {S} (H : S.Unique z j)
include H

theorem no_horizontal (hx : 0 < x) (hd : E < 2*x)
    (Q : S.Quote z v (u + a • S.normal j) E)
    (T : S.Quote z v (u + x • extend p + b • S.normal j) (E+x))
    (i : I) (hr : S.speed v (S.row j) i = 0) : S.speed v p i ≤ 0 := by
  by_contra! h
  have hi : i ≠ j := by
    intro he
    subst i
    have h₀ := S.live v _ _ h.ne'
    simp [speed,step,h₀,S.dual v j h₀] at hr
  have h₁ := ticket3 H.deep T.nn (H.other _ hi)
  rw [T.cost] at h₁
  have h₂ := Q.nn i
  have h₃ : (1:ℝ) ≤ (S.speed v p i:ℝ) := by exact_mod_cast (show 1 ≤ S.speed v p i by omega)
  have h₄ := S.speed_eval v (S.row j) i
  rw [hr,Int.cast_zero] at h₄
  rw [S.speed_eval] at h₃
  have h₅ : S.normal j (embed (S.step v i)) = 0 := by unfold normal; linarith
  simp only [coord,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,h₅] at h₁ h₂
  nlinarith

theorem expose (hx : 0 < x) (hd : E < 2*x) (hv : S.level j v = 1) (hp : extend p (Y z v) = 1)
    (Q : S.Quote z v (u + a • S.normal j) E)
    (T : S.Quote z v (u + x • extend p + b • S.normal j) (E+x))
    (w : S.First j) (h₀ : u (S.Z z j w) = E) (h₁ : extend p (S.Z z j w) = -1) :
    ∃ i l, S.speed v (S.row j) i = -1 ∧ 0 < S.speed v (S.row j) l ∧
      1 ≤ S.speed v p l + S.speed v (S.row j) l * S.speed v p i ∧
      (u + a • S.normal j) (embed (S.step v l)) = 0 ∧
      (u + a • S.normal j) (embed (S.step v i)) = 0 := by
  let U := u + a • S.normal j
  have hnf : S.normal j (Y z v) = 0 := by rw [H.level_eval,hv]; norm_num
  have he : U (S.Z z j w) = E := by simp [U,H.Z_zero,h₀]
  obtain ⟨m,hm,hm'⟩ := S.displacement v (S.Z z j w) z (by
    intro i
    obtain ⟨w',hw'⟩ := width_at (Y (V := V) z) (S.normal i)
    exact (S.Z_le w z (S.normal i)).trans (hw'.ge.trans ((S.chart z).feasible w' i)))
  have hq : ∀ i, 0 < m i → U (embed (S.step v i)) = 0 := by
    have h₂ := hm' U
    rw [he,show U (Y z v) = E from Q.hit,sub_self] at h₂
    have h₃ := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (show 0 ≤ -U (embed (S.step v i)) from Q.nn i) (hm i))).mp h₂
    intro i hi
    exact neg_eq_zero.mp ((mul_eq_zero.mp (h₃ _ (Finset.mem_univ i))).resolve_right hi.ne')
  have hb (q : L4 →+ ℤ) : ∑ i, (S.speed v q i:ℝ)*m i =
      extend q (Y z v) - extend q (S.Z z j w) := by
    simp_rw [S.speed_eval]
    exact hm' _
  have hz := hb (S.row j)
  change _ = S.normal j (Y z v) - S.normal j (S.Z z j w) at hz
  rw [hnf,H.Z_zero,sub_self] at hz
  have ha : 0 < ∑ i, (S.speed v p i:ℝ)*m i := by rw [hb,hp,h₁]; norm_num
  obtain ⟨i,l,hi,hl,hi',hl',he'⟩ := choose_pair (S.slope_bound v hv) hm hz ha
    (fun i _ hr => H.no_horizontal hx hd Q T i hr)
  exact ⟨i,l,hi',hl',he',hq _ hl,hq _ hi⟩

end Unique
end Oda.Concrete.Smooth
