import Gates

/-! Four independent tight rows at a unit-adjoint vertex; coordinates
are real until their arithmetic has been established. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} (S : Smooth V I)

def adj (x : R4) : Prop := ∀ i, S.normal i x ≤ (S.height i:ℝ)-1
def tight (x : R4) (i : I) : Prop := S.normal i x = (S.height i:ℝ)-1
def corner (x : R4) : Prop := ∀ w : R4, (∀ i, S.tight x i → S.normal i w = 0) → w = 0

structure Frame (x : R4) where
  b : Fin 4 → I
  tight : ∀ i, S.tight x (b i)
  sep : ∀ w : R4, (∀ i, S.normal (b i) w = 0) → w = 0

theorem frame {x : R4} (hc : S.corner x) : Nonempty (S.Frame x) := by
  classical
  let T := S.normal '' {i | S.tight x i}
  obtain ⟨B,hB,hsp,hi⟩ := exists_linearIndependent ℝ T
  letI : Finite B := hi.finite
  letI : Fintype B := Fintype.ofFinite _
  let F : R4 →ₗ[ℝ] (B → ℝ) := LinearMap.pi (fun i => i.val)
  have hf : Function.Injective F := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hc
    intro i h
    have hm : S.normal i ∈ Submodule.span ℝ B := by
      rw [hsp]
      exact Submodule.subset_span ⟨i,h,rfl⟩
    exact Submodule.span_induction (p := fun g _ => g (u-v) = 0)
      (fun g hg => (map_sub g u v).trans (sub_eq_zero.mpr (congrFun huv ⟨g,hg⟩)))
      (by simp) (fun g f _ _ h₁ h₂ => by simp [h₁,h₂]) (fun a g _ h' => by simp [h']) hm
  have h₁ := LinearMap.finrank_le_finrank_of_injective hf
  have h₂ := hi.fintype_card_le_finrank
  change Fintype.card B ≤ Module.finrank ℝ (Module.Dual ℝ R4) at h₂
  rw [Subspace.dual_finrank_eq] at h₂
  have he : Fintype.card B = 4 := by
    rw [Module.finrank_pi (ι := B) ℝ] at h₁
    simpa [R4] using le_antisymm h₂ h₁
  let e : Fin 4 ≃ B := (Fintype.equivFinOfCardEq he).symm
  have hh (k : Fin 4) : ∃ i, S.tight x i ∧ S.normal i = (e k).val := hB (e k).property
  choose b hb he' using hh
  refine ⟨b,hb,?_⟩
  intro w hw
  apply hf
  rw [map_zero]
  ext i
  obtain ⟨k,rfl⟩ := e.surjective i
  change (e k).val w = 0
  rw [← he',hw]

namespace Frame
variable {S} {x : R4} (B : S.Frame x)
def iso : R4 ≃ₗ[ℝ] R4 :=
  LinearEquiv.ofInjectiveEndo (LinearMap.pi (fun i => S.normal (B.b i))) (by
    intro u v h
    apply sub_eq_zero.mp
    apply B.sep
    intro i
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun h i))

def d (i : Fin 4) := B.iso.symm (Pi.single i (1:ℝ))

theorem dual (k i : Fin 4) : S.normal (B.b k) (B.d i) = if k=i then 1 else 0 := by
  change B.iso (B.iso.symm (Pi.single i (1:ℝ))) k = _
  rw [LinearEquiv.apply_symm_apply,Pi.single_apply]

theorem injective : Function.Injective B.b := by
  intro i k h
  by_contra! hn
  have h' := B.dual i k
  rw [h,B.dual,if_neg hn,if_pos rfl] at h'
  exact one_ne_zero h'

theorem ext {v w : R4} (h : ∀ i, S.normal (B.b i) v = S.normal (B.b i) w) : v = w := by
  apply sub_eq_zero.mp
  exact B.sep _ (fun i => by rw [map_sub,h,sub_self])

theorem expand (p : R4 →ₗ[ℝ] ℝ) (w : R4) :
    p w = ∑ i, p (B.d i)* S.normal (B.b i) w := by
  have e : w = ∑ i, S.normal (B.b i) w • B.d i := by
    apply B.ext
    intro i
    simp [map_sum,B.dual]
  conv => lhs; rw [e]
  simp [map_sum,mul_comm]

end Frame
end Oda.Concrete.Smooth
