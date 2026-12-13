import Lift

noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity.Frame

variable {ι α X M : Type*} [Fintype α] [DecidableEq α] [AddCommGroup M]
  [AddCommGroup X] [Module ℝ X] (D : Frame M α ι)

/-- A basis chart for the kernel of an integral primitive row, with
integral extensions vanishing at v₀ = z + 2w. -/
structure Chart (z : M) (e : M →+ X) where
  p : X →ₗ[ℝ] ℝ
  g : ι → X →ₗ[ℝ] ℝ
  base : p (e (z + (2:ℤ) • D.w)) = 1
  zero : ∀ i, g i (e (z + (2:ℤ) • D.w)) = 0
  kernel : ∀ j, p (e (D.b j)) = 0
  pair : ∀ i j, g i (e (D.b j)) =
    (if j = D.src i then 1 else 0) - (if j = D.dst i then 1 else 0)
  integral : ∀ m, ∃ k : ℤ, p (e m) = (k:ℝ)
  extIntegral : ∀ i m, ∃ k : ℤ, g i (e m) = (k:ℝ)

variable {D} {z : M} {e : M →+ X}
namespace Chart
variable (C : D.Chart z e)

def f : Option ι → X →ₗ[ℝ] ℝ
  | none => C.p
  | some i => C.g i + (D.q i:ℝ) • C.p

def y (_C : D.Chart z e) : X := e (z + (2:ℤ) • D.w) + (2:ℝ) • ∑ j, D.θ j • e (D.b j)

omit [Fintype α] in
theorem base_value (i : ι) : C.f (some i) (e (z + (2:ℤ) • D.w)) = (D.q i:ℝ) := by
  simp only [f, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, C.zero, C.base,
    zero_add, mul_one]

omit [Fintype α] in
theorem integral_lift (i : Option ι) (m : M) : ∃ k : ℤ, C.f i (e m) = (k:ℝ) := by
  obtain ⟨a,ha⟩ := C.integral m
  cases i with
  | none => exact ⟨a,ha⟩
  | some i =>
    obtain ⟨b,hb⟩ := C.extIntegral i m
    refine ⟨b + D.q i * a,?_⟩
    simp [f,ha,hb]

omit [Fintype α] in
theorem odd_lift (i : Option ι) : ∃ k : ℤ, C.f i (e z) = ((2*k+1:ℤ):ℝ) := by
  have hb : ∃ k : ℤ, C.f i (e (z + (2:ℤ) • D.w)) = ((2*k+1:ℤ):ℝ) := by
    cases i with
    | none => exact ⟨0,by simpa using C.base⟩
    | some i =>
      obtain ⟨k,hk⟩ := oddBase_odd (D.a i) (D.d i)
      exact ⟨k,by rw [C.base_value, q, hk]⟩
  obtain ⟨k,hk⟩ := hb
  obtain ⟨t,ht⟩ := C.integral_lift i D.w
  refine ⟨k-t,?_⟩
  rw [two_zsmul, map_add, map_add, map_add, map_add, ht] at hk
  push_cast at hk ⊢
  linarith

theorem proj_sum (a : α → ℝ) :
    C.p (∑ j, a j • e (D.b j)) = 0 := by
  simp only [map_sum, map_smul, C.kernel, smul_zero, Finset.sum_const_zero]

theorem diff_sum (i : ι) (a : α → ℝ) :
    C.f (some i) (∑ j, a j • e (D.b j)) = a (D.src i) - a (D.dst i) := by
  simp only [f, LinearMap.add_apply, LinearMap.smul_apply, C.proj_sum, smul_zero, add_zero]
  simp [map_sum, C.pair, mul_sub, mul_ite, Finset.sum_sub_distrib]

theorem foot_value : C.f none C.y = 1 := by
  change C.p _ = _
  rw [y,map_add,map_smul,C.base,C.proj_sum,smul_zero,add_zero]

theorem lift_value (i : ι) : C.f (some i) C.y = D.lam i := by
  rw [y,map_add,C.base_value,map_smul,C.diff_sum,smul_eq_mul]
  rfl

omit [DecidableEq α] in
theorem rep_eq (m : α → ℤ) : e (D.representative z m) =
    e (z + (2:ℤ) • D.w) + (2:ℝ) • ∑ j, (m j : ℝ) • e (D.b j) := by
  unfold representative offset
  rw [smul_add,← add_assoc,map_add e (z + (2:ℤ) • D.w),map_zsmul,map_sum]
  simp only [map_zsmul, Int.cast_smul_eq_zsmul, two_smul]

theorem rep_foot (m : α → ℤ) : C.f none (e (D.representative z m)) = 1 := by
  change C.p _ = _
  rw [rep_eq (D := D) (z := z) (e := e) m, map_add, map_smul, C.base, C.proj_sum, smul_zero, add_zero]

theorem rep_kernel (m : α → ℤ) (i : ι) :
    unlift C.f C.y (some i) (e (D.representative z m)) = D.deviation m i := by
  rw [unlift, LinearMap.sub_apply, LinearMap.smul_apply, C.rep_foot, smul_eq_mul, mul_one,
    C.lift_value,rep_eq (D := D) (z := z) (e := e) m,map_add,C.base_value,map_smul,C.diff_sum,smul_eq_mul]
  unfold lam liftValue q deviation
  ring

variable [Fintype ι]

/-- Primal norm in the chart; this is an actual quadratic form on X. -/
def cost (u : X) : ℝ :=
  (C.f none u)^2 / D.s₂ + ∑ i, D.c i * (unlift C.f C.y (some i) u)^2

theorem pythagoras (m : α → ℤ) :
    C.cost (e (D.representative z m)) = 1/D.s₂ + ∑ i, D.c i * (D.deviation m i)^2 := by
  simp only [cost, C.rep_foot, one_pow, C.rep_kernel]

end Chart
end Oda.Parity.Frame
