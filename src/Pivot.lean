import Ground
import Debit

/-! Lattice and support facts used for the singular section. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} [Nonempty V]
  (S : Smooth V I) {j : I} {z : L4}

omit [Fintype I] [Nonempty V] in
theorem speed_eval (v : V) (p : L4 →+ ℤ) (i : I) :
    (S.speed v p i:ℝ) = -extend p (embed (S.step v i)) := by
  rw [extend_at,speed,Int.cast_neg]

omit [Nonempty V] in
theorem slope_bound (v : V) (hv : S.level j v = 1) (i : I) :
    -1 ≤ S.speed v (S.row j) i := by
  unfold speed
  by_cases hi : S.row i v = S.height i
  · obtain ⟨w,k,hk,hw⟩ := S.edge_exists v i hi
    have he : S.level j w = 1 - k*S.row j (S.step v i) := by
      unfold level at hv ⊢
      rw [hw,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id]
      omega
    have h₁ := S.level_nonneg j w
    by_contra! hx
    nlinarith
  simp [step,hi]

omit [Nonempty V] in
theorem descend (v : V) (hv : S.level j v = 1) (i : I)
    (hi : S.speed v (S.row j) i = -1) :
    ∃ t : V, S.level j t = 0 ∧ t.val = v.val + S.step v i := by
  have h₀ : S.row j (S.step v i) = 1 := by unfold speed at hi; omega
  have h₁ : S.row i v = S.height i := by
    by_contra h
    simp [step,h] at h₀
  obtain ⟨w,k,hk,hw⟩ := S.edge_exists v i h₁
  have he : S.level j w = 1 - k := by
    unfold level at hv ⊢
    rw [hw,map_add,map_zsmul,h₀,zsmul_eq_mul,Int.cast_id]
    omega
  have h₂ := S.level_nonneg j w
  have h₃ : k = 1 := by omega
  exact ⟨w,by omega,by simpa [h₃] using hw⟩

omit [Fintype I] [Nonempty V] in
theorem live (v : V) (p : L4 →+ ℤ) (i : I) (h : S.speed v p i ≠ 0) :
    S.row i v = S.height i := by
  by_contra h'
  simp [speed,step,h'] at h

omit [Fintype I] [Nonempty V] in
theorem pivot (v t : V) (hv : S.level j v = 1) (ht : S.level j t = 0)
    (i l : I) (hi : S.speed v (S.row j) i = -1) (hl : 0 < S.speed v (S.row j) l)
    (he : t.val = v.val + S.step v i) :
    S.row l t = S.height l ∧
    embed (S.step t l) =
      embed (S.step v l) + (S.speed v (S.row j) l:ℝ) • embed (S.step v i) := by
  have h₀ := S.live v _ i (show S.speed v (S.row j) i ≠ 0 by omega)
  have h₁ := S.live v _ _ hl.ne'
  have h₂ := (S.level_zero _ _).mp ht
  have h₃ (m : I) (hm : S.row m v = S.height m) (hne : m ≠ i) :
      S.row m t = S.height m := by
    have hx := S.off_step v m i hm hne
    rw [normal,extend_at] at hx
    rw [he,map_add,hm]
    have hzero : S.row m (S.step v i) = 0 := by exact_mod_cast hx
    rw [hzero,add_zero]
  have h₄ := h₃ l h₁ (by rintro rfl; omega)
  refine ⟨h₄,?_⟩
  let q := embed (S.step t l)
  have heq : q = embed (S.step v l) + (-S.normal i q) • embed (S.step v i) := by
    apply sub_eq_zero.mp
    apply S.separates v
    intro m hm
    change S.normal m _ = 0
    rw [map_sub,map_add,map_smul,smul_eq_mul]
    by_cases hmi : m = i
    · subst m
      rw [S.at_step _ _ h₀,S.off_step _ _ _ h₀ (by rintro rfl; omega)]
      ring
    rw [S.off_step _ _ _ hm hmi]
    by_cases hml : m = l
    · subst m
      unfold q
      rw [S.at_step _ _ h₄,S.at_step _ _ h₁]
      ring
    unfold q
    rw [S.off_step _ _ _ (h₃ m hm hmi) hml,S.off_step _ _ _ hm hml]
    ring
  have h₅ : S.normal j q = 0 :=
    S.off_step _ _ _ h₂ (by rintro rfl; have := (S.level_zero j v).mpr h₁; omega)
  have hr : S.normal j (embed (S.step v i)) = 1 := by
    have := S.speed_eval v (S.row j) i
    rw [hi] at this
    unfold normal
    push_cast at this; linarith
  have heval := congrArg (S.normal j) heq
  rw [map_add,map_smul,smul_eq_mul,hr,h₅,mul_one] at heval
  have hn : -S.normal i q = (S.speed v (S.row j) l:ℝ) := by
    rw [S.speed_eval]
    unfold normal at heval
    change -extend (S.row i) q = _
    linarith
  rwa [hn] at heq

end Oda.Concrete.Smooth
