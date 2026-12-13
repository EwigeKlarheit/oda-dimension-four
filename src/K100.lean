import K99

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Bend
variable (B : S.Bend v w i j h k g l r a b c d')
include B

theorem force_y {p q:ℤ} (hz:S.Near z i j) (hr:1≤r) (hp:0<p) (hq:0<q)
    (A:S.Ask z i j h k p q m) : 0≤a ∧ 1≤c := by
  have ha := B.need_y hz hr hp hq A
  have hb := B.swap.need_y hz hr hq hp A.swap
  refine ⟨ha,?_⟩
  by_contra! hc
  have hd : 1≤d' := by have := B.positive hz;omega
  have bound (x y:ℤ) (P:S.Pos i j h k 2 1 x y) : 1≤y ∧ r≤d'*y := by
    have := mul_nonpos_of_nonpos_of_nonneg (show c≤0 by omega) P.nn.2.2.1
    have := (B.yl P).2
    exact ⟨pos_of_mul_pos_right (show 0<d'*y by omega) (by omega),by omega⟩
  by_cases hb' : 1≤b
  · by_cases hd' : r≤d'
    · exact A.forbid B.base hp hq (B.swap.good_y hr hb' hd').swap
        (fun x y P=>⟨P.nn.2.2.1,(bound _ _ P).1⟩)
    obtain ⟨he,hf⟩ := B.swap.deficient hr hb' (by omega)
    apply A.forbid B.base hp hq (B.swap.bad_y (by omega) he hf).swap
    intro x y P
    obtain ⟨h₁,h₂⟩ := bound _ _ P
    refine ⟨P.nn.2.2.1,?_⟩
    by_contra! h;rw [show y=1 by omega,mul_one] at h₂;omega
  have ha' : 1≤a := by have := B.positive hz;omega
  obtain ⟨h₁,h₂⟩ := B.deficient hr ha' (by omega)
  apply A.forbid B.base hp hq (B.mixed_y h₁ h₂ (by omega) hd)
  intro x y P;have hv := (B.yl P).1
  rw [h₁,show b=0 by omega] at hv;exact ⟨by omega,(bound _ _ P).1⟩

theorem cover_y (hr:1≤r) (ha:0≤a) (hb:0≤b) (hc:1≤c) (hd:1≤d')
    (P:S.Pos i j h k 2 1 t s) (hx:0<a*t) :
    ∃ x y:ℤ,S.Pos i j h k 2 1 x y ∧ x≤t ∧ y≤s ∧ x+y≤2 := by
  have ha' := pos_of_mul_pos_left hx P.nn.2.2.1
  have ht := pos_of_mul_pos_right hx ha
  have hs := P.nn.2.2.2
  by_cases he : r≤c
  · exact ⟨1,0,B.good_y hr ha' he,by omega,hs,by omega⟩
  obtain ⟨h₁,h₂⟩ := B.deficient hr ha' (by omega)
  by_cases ht' : 2≤t
  · exact ⟨2,0,B.bad_y (by omega) h₁ h₂,ht',hs,by omega⟩
  have hs' : 1≤s := by
    by_contra! h
    have hh := (B.yl P).2
    rw [show t=1 by omega,show s=0 by omega,mul_zero,mul_one] at hh;omega
  by_cases he' : b=0
  · exact ⟨1,1,B.mixed_y h₁ h₂ he' hd,by omega,hs',by omega⟩
  by_cases hf : r≤d'
  · exact ⟨0,1,(B.swap.good_y hr (by omega) hf).swap,by omega,hs',by omega⟩
  obtain ⟨h₃,h₄⟩ := B.swap.deficient hr (by omega) (by omega)
  refine ⟨1,1,?_,by omega,hs',by omega⟩
  apply B.base.mix (n:=2) (m:=1) (B.bad_y (by omega) h₁ h₂)
    (B.swap.bad_y (by omega) h₃ h₄).swap (by omega) (by omega) (by omega) <;> ring

end Bend

end Oda.Concrete.Smooth

