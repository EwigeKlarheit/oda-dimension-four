import Axis

/-! A primitive integral covector p parallel to the base has coefficients
of magnitude at most one if the projected kernel lifts to a common face.
We only need that every two-coordinate projection of rank two on this
face is integrally onto. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}

namespace Walls
variable {W U T : S.Walls z}
namespace Pole
variable (P : W.Pole U T)

theorem linear [Fintype I] {q : L4 →+ ℤ} (h : q P.k = 0) :
    ∃ a b c : ℤ, ∀ v : R4, extend q v = (a:ℝ)*W.f v + b*U.f v + c*T.f v := by
  obtain ⟨x,hx₁,hx₂,hx₃,_⟩ := W.lift4 U T P.full 1 0 0 0
  obtain ⟨y,hy₁,hy₂,hy₃,_⟩ := W.lift4 U T P.full 0 1 0 0
  obtain ⟨t,ht₁,ht₂,ht₃,_⟩ := W.lift4 U T P.full 0 0 1 0
  refine ⟨q x,q y,q t,fun v => ?_⟩
  let w := v - W.f v • embed x - U.f v • embed y - T.f v • embed t
  have he : w = S.normal P.r w • embed P.k := by
    apply P.axis <;>
      simp [w,at_vec,hx₁,hx₂,hx₃,hy₁,hy₂,hy₃,ht₁,ht₂,ht₃]
  have hh : extend q w = 0 := by
    conv => lhs;rw [he]
    rw [map_smul,extend_at,h,Int.cast_zero,smul_zero]
  simp only [w,map_sub,map_smul,extend_at,smul_eq_mul] at hh
  linarith

end Pole

structure Horizontal (R : S.Ridge) (k : L4) (q : L4 →+ ℤ) : Prop where
  primitive : ∃ v, q v = 1
  vanish : q k = 0
  annih : ∀ v : L4, S.row R.a v = 0 → S.row R.b v = 0 → q v = 0
  move : ∀ v : R4, extend q v = 0 → ∃ t : ℝ, R.free (v+t • embed k)

namespace Horizontal
variable {R : S.Ridge} {k : L4} {q : L4 →+ ℤ}
  (H : Horizontal R k q)
include H

theorem coefficient [Fintype I] {a b c : ℤ} (h : W.onto3 U T)
    (hw : W.f (embed k) = 0) (hu : U.f (embed k) = 0)
    (he : ∀ v : R4, extend q v = (a:ℝ)*W.f v + b*U.f v + c*T.f v) :
    -1 ≤ c ∧ c ≤ 1 := by
  by_cases hc : c = 0
  · omega
  have hr : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  have hs : W.onto2 U R := by
    intro r s
    obtain ⟨w,h₁,h₂,h₃⟩ := h r s (-((a:ℝ)*r+b*s)/c)
    have hh : extend q w = 0 := by
      rw [he,h₁,h₂,h₃,mul_div_cancel₀ _ hr,add_neg_cancel]
    obtain ⟨t,ht⟩ := H.move w hh
    exact ⟨_,ht,by rw [map_add,map_smul,hw,smul_zero,add_zero,h₁],
      by rw [map_add,map_smul,hu,smul_zero,add_zero,h₂]⟩
  obtain ⟨x,hx⟩ := H.primitive
  obtain ⟨w,ha,hb,h₁,h₂⟩ := W.two_lift U R hs (W.p x) (U.p x)
  have hw' := H.annih w ha hb
  have hi := he (embed (x-w))
  rw [at_vec,at_vec,at_vec,extend_at,map_sub,map_sub,map_sub,h₁,h₂,hw',hx] at hi
  simp only [sub_self,sub_zero,Int.cast_zero,Int.cast_one,mul_zero,zero_add] at hi
  have ht : c*T.p (x-w) = 1 := by exact_mod_cast hi.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one ht with h'|h' <;> omega

omit H in
theorem bound [Fintype I] {P : W.Pole U T}
    (H' : Horizontal R P.k q) {v : L4}
    (hv : W.p v = 1) (hu : U.p v = 1) (ht : T.p v = 1) : -3 ≤ q v ∧ q v ≤ 3 := by
  obtain ⟨a,b,c,hh⟩ := P.linear H'.vanish
  have hc := H'.coefficient P.surj P.kernel.1 P.kernel.2.1 hh
  have h₁ : U.onto3 T W := by
    intro x y z
    obtain ⟨w,hx,hy,hz⟩ := P.surj z x y
    exact ⟨w,hy,hz,hx⟩
  have h₂ : T.onto3 W U := by
    intro x y z
    obtain ⟨w,hx,hy,hz⟩ := P.surj y z x
    exact ⟨w,hz,hx,hy⟩
  have ha := H'.coefficient (a:=b) (b:=c) (c:=a) h₁ P.kernel.2.1 P.kernel.2.2
    (fun w => by rw [hh];ring)
  have hb := H'.coefficient (a:=c) (b:=a) (c:=b) h₂ P.kernel.2.2 P.kernel.1
    (fun w => by rw [hh];ring)
  have h' := hh (embed v)
  simp only [extend_at,at_vec,hv,hu,ht,Int.cast_one,mul_one] at h'
  have hq : q v = a+b+c := by exact_mod_cast h'
  omega

end Horizontal
end Walls
end Oda.Concrete.Smooth
