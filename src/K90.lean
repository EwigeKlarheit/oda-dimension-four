import K89

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Board
variable (M : S.Board v i j h k)
include M

/-- Detect the exact singleton obstruction on the only vanishing side h.
The witness y rules out residual slope on the other chart side. -/
theorem stop_pair (hd:∀ r,3≤S.D z r) (hi:S.sl i x=1) (hj:S.sl j x=1)
    (ht:∀ g,S.brim i j g → 0≤S.sl g x ∧ (S.sl g x=0→g=h))
    (hn:¬Site V 1 x)
    (hy:Site V 1 y) (hs:S.sl i y+S.sl j y=1) (hh:S.sl h y=0) (hk:0<S.sl k y) :
    ∃ (g:I) (c:ℤ) (u w:V), S.Triangle v u w i j g h k 1 c 0 ∧ 0<c := by
  have no (d) (hd:Site V 1 d) (hi':S.sl i d=1) (hj':S.sl j d=1) (hh:S.sl h d=0) : False :=
    hn (base_pair (R:=fun r=>r=h) ⟨v,M.i0,M.j0⟩ M.ij hi hj ht hd hi' hj'
      (fun _ e=>e.symm ▸ hh))
  have hn₀ : ¬S.Pos i j h k 1 1 0 0 := by
    rintro ⟨d,hd,hi',hj',hh,_⟩;exact no d hd hi' hj' hh
  obtain ⟨g,c,d',u,w,T⟩ := M.triangle_of_missing hn₀
  have hb : d'=0 := by
    have hh' := (S.sl_iff _).mp hy g
    rw [T.plane,hh,mul_zero] at hh'
    have hd' := nonneg_of_mul_nonneg_left (show 0≤d'*S.sl k y by omega) hk
    by_contra! he
    obtain ⟨d,hd,hi',hj',_,hh'⟩ := T.swap.one_cost (t:=1) (s:=1) zero_le_one zero_le_one (by omega)
    exact no d hd hi' hj' hh'
  subst d'
  have he := T.depth z
  rw [zero_mul] at he
  have := hd i;have := hd j;have := hd g;have := hd h
  exact ⟨g,c,u,w,T,pos_of_mul_pos_left (show 0<c*S.D z h by omega) (by omega)⟩

theorem stop_high (hd:∀ r,3≤S.D z r) (hi:S.sl i x=2)
    (ht:∀ g,S.adjacent i g → 0≤S.sl g x ∧ (S.sl g x=0→g=j))
    (hn:¬Site V 1 x)
    (hy:Site V 1 y) (hy₁:S.sl i y=1) (hy₂:S.sl j y=0) (hy₃:0<S.sl h y)
    (hd':Site V 1 d) (hd₁:S.sl i d=1) (hd₂:S.sl j d=0) (hd₃:0<S.sl k d) :
    ∃ w g e,S.Board w g j h k ∧ S.Lid i j g e ∧ 0<e := by
  obtain ⟨w,g,e,N,L⟩ := M.cap (fun hr=>hn (high_criterion hi hr ht)) hy
    hy₁ hy₂ hy₃ hd' hd₁ hd₂ hd₃
  exact ⟨w,g,e,N,L,L.positive hd⟩

end Board

end Oda.Concrete.Smooth

