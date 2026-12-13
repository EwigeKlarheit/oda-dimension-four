import J46

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Board
open Oda.Concrete.Planar
variable {i j h k l : I} {v w : V} {x y d : L4} {t r : ℤ} (M : S.Board v i j h k)
include M


theorem plane_rule (f : R4 →ₗ[ℝ] ℝ) (r u d : R4)
    (hr : r ∈ axis S i j) (hu : u ∈ axis S i j) (hd : d ∈ axis S i j)
    (hf : f r ≠ 0) (hne : u ≠ 0) (h₀ : f u=0) (h₁ : f d=0) :
    ∃ t : ℝ, d = t • u := by
  have go (z : R4) (hz : z ∈ axis S i j) (he : f z = 0) :
      S.normal h z * S.normal k u = S.normal k z * S.normal h u := by
    let D := S.normal h z * S.normal k u - S.normal k z * S.normal h u
    have hₐ : D*f (embed (S.step v h))=0 := by
      unfold D
      linear_combination -(S.normal k z * (M.eval hu f) - S.normal k u * (M.eval hz f)
        - S.normal k z*h₀ + S.normal k u*he)
    have hᵦ : D*f (embed (S.step v k))=0 := by
      unfold D
      linear_combination -(S.normal h u * (M.eval hz f) - S.normal h z * (M.eval hu f)
        - S.normal h u*he + S.normal h z*h₀)
    by_contra hh
    have hn : D ≠ 0 := sub_ne_zero.mpr hh
    apply hf
    rw [M.eval hr f,(mul_eq_zero.mp hₐ).resolve_left hn,(mul_eq_zero.mp hᵦ).resolve_left hn];ring
  have he := go d hd h₁
  by_cases ha : S.normal h u = 0
  · have hb : S.normal k u ≠ 0 := by
      intro hb;apply hne;rw [M.coords hu,ha,hb];simp
    rw [ha,mul_zero] at he
    refine ⟨S.normal k d / S.normal k u,M.eq_axis hd ((axis S i j).smul_mem _ hu) ?_ ?_⟩
    · rw [map_smul,ha,smul_zero];exact (mul_eq_zero.mp he).resolve_right hb
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hb]
  refine ⟨S.normal h d / S.normal h u,M.eq_axis hd ((axis S i j).smul_mem _ hu) ?_ ?_⟩
  · rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ha]
  rw [map_smul,smul_eq_mul];field_simp;exact he.symm

theorem plane (a : L4) : ∃ P : Pad, P.axis = axis S i j ∧ P.a = a := by
  let F := S.sl h
  let G := S.sl k
  refine ⟨⟨axis S i j,a,fun x => (Walls.mark (F x),Walls.mark (G x)),?_,M.plane_rule⟩,rfl,rfl⟩
  intro x y hx hy he
  rw [←map_sub,mem_int,map_sub,map_sub,sub_eq_zero,sub_eq_zero] at hx hy
  obtain ⟨d,ha,hb,hc,hd⟩ := M.site (S.sl i a) (S.sl j a) ((F x+F y)/2) ((G x+G y)/2)
  have hm := Walls.half_mark (congrArg Prod.fst he)
  have hn := Walls.half_mark (congrArg Prod.snd he)
  change (F x + F y) / 2 + (F x + F y) / 2 = F x+F y at hm
  change (G x + G y) / 2 + (G x + G y) / 2 = G x+G y at hn
  refine ⟨d,M.eq ?_ ?_ ?_ ?_⟩ <;> unfold F G sl at * <;> rw [map_add,map_add] <;> omega

end Board

end Oda.Concrete.Smooth

