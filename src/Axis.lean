import Trilift

/-! Choosing a lattice unit along the common fiber and proving that
every original row is either constant or has unit slope along it. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}

namespace Walls
variable (W U T : S.Walls z)

def onto3 := ∀ a b c : ℝ, ∃ w : R4, W.f w = a ∧ U.f w = b ∧ T.f w = c

theorem direction : ∃ w : R4, W.f w = 0 ∧ U.f w = 0 ∧ T.f w = 0 ∧ w ≠ 0 := by
  let F : R4 →ₗ[ℝ] R4 := LinearMap.pi ![W.f,U.f,T.f,0]
  by_contra! h
  have hi : Function.Injective F := by
    intro u v huv
    have h' (i) := congrFun huv i
    exact sub_eq_zero.mp (h (u-v)
      (by rw [map_sub];exact sub_eq_zero.mpr (h' 0))
      (by rw [map_sub];exact sub_eq_zero.mpr (h' 1))
      (by rw [map_sub];exact sub_eq_zero.mpr (h' 2)))
  obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp hi (fun _ => 1)
  exact zero_ne_one (congrFun hw 3)

theorem lift_real (h : W.onto3 U T) {w : R4} (h₁ : W.f w = 0) (h₂ : U.f w = 0)
    (h₃ : T.f w = 0) {r : I} (hr : S.normal r w ≠ 0) : W.onto4 U T r := by
  intro a b c d
  obtain ⟨y,ha,hb,hc⟩ := h a b c
  refine ⟨y + ((d-S.normal r y)/S.normal r w) • w,?_⟩
  simp only [map_add,map_smul,smul_eq_mul,h₁,h₂,h₃,mul_zero,add_zero,ha,hb,hc,
    div_mul_cancel₀ _ hr,add_sub_cancel,true_and]

theorem ext4 {r : I} (h : W.onto4 U T r) {x y : R4} (h₁ : W.f x = W.f y)
    (h₂ : U.f x = U.f y) (h₃ : T.f x = T.f y) (h₄ : S.normal r x = S.normal r y) : x=y := by
  let F : R4 →ₗ[ℝ] R4 := LinearMap.pi ![W.f,U.f,T.f,S.normal r]
  have hi : Function.Surjective F := by
    intro w
    obtain ⟨z,h₀,h₁',h₂',h₃'⟩ := h (w 0) (w 1) (w 2) (w 3)
    refine ⟨z,?_⟩
    ext i
    fin_cases i <;> first | exact h₀ | exact h₁' | exact h₂' | exact h₃'
  apply LinearMap.injective_iff_surjective.mpr hi
  ext i
  fin_cases i <;> first | exact h₁ | exact h₂ | exact h₃ | exact h₄

structure Pole where
  r : I
  full : W.onto4 U T r
  k : L4
  ga : W.p k = 0
  gb : U.p k = 0
  gc : T.p k = 0
  val : S.row r k = 1

theorem pole [Fintype I] (h : W.onto3 U T) : Nonempty (W.Pole U T) := by
  obtain ⟨w,h₁,h₂,h₃,hw⟩ := W.direction U T
  obtain ⟨r,hr⟩ := S.goes hw
  have hf := W.lift_real U T h h₁ h₂ h₃ hr.ne'
  obtain ⟨k,a,b,c,d⟩ := W.lift4 U T hf 0 0 0 1
  exact ⟨r,hf,k,a,b,c,d⟩

namespace Pole
variable {W U T} (P : W.Pole U T)

include P in
theorem surj : W.onto3 U T := by
  intro a b c
  obtain ⟨w,ha,hb,hc,_⟩ := P.full a b c 0
  exact ⟨w,ha,hb,hc⟩

theorem kernel : W.f (embed P.k) = 0 ∧ U.f (embed P.k) = 0 ∧ T.f (embed P.k) = 0 := by
  simp only [at_vec,P.ga,P.gb,P.gc,Int.cast_zero,and_self]

theorem axis {x : R4} (h₁ : W.f x = 0) (h₂ : U.f x = 0) (h₃ : T.f x = 0) :
    x = S.normal P.r x • embed P.k := by
  have he : S.normal P.r (embed P.k) = 1 := by rw [normal,extend_at,P.val,Int.cast_one]
  apply W.ext4 U T P.full <;>
    simp only [map_smul,P.kernel.1,P.kernel.2.1,P.kernel.2.2,h₁,h₂,h₃,he,
      smul_eq_mul,mul_zero,mul_one]

theorem units [Fintype I] (r : I) : -1 ≤ S.row r P.k ∧ S.row r P.k ≤ 1 := by
  by_cases h : S.row r P.k = 0
  · omega
  have hn : S.normal r (embed P.k) ≠ 0 := by rw [normal,extend_at];exact_mod_cast h
  have hf := W.lift_real U T P.surj P.kernel.1 P.kernel.2.1 P.kernel.2.2 hn
  obtain ⟨k,h₁,h₂,h₃,h₄⟩ := W.lift4 U T hf 0 0 0 1
  have he := P.axis (x := embed k) (by rw [at_vec,h₁,Int.cast_zero])
    (by rw [at_vec,h₂,Int.cast_zero]) (by rw [at_vec,h₃,Int.cast_zero])
  have hh := congrArg (S.normal r) he
  simp only [map_smul,normal,extend_at,smul_eq_mul,h₄,Int.cast_one] at hh
  have hi : S.row r P.k * S.row P.r k = 1 := by rw [mul_comm];exact_mod_cast hh.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hi with h'|h' <;> omega

end Pole
end Walls
end Oda.Concrete.Smooth
