import L78

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

structure Pyramid (S:Smooth V I) (v w u:V) (i j h k l:I) (n b:ℤ) : Prop where
  cap : S.Shelter v w i j h k l n (1-n) b (-1)
  right : S.Board u i j l h

namespace Blank
variable (X:S.Blank v i j h k)
include X

theorem pyramid {p:R4} (R:S.Outside z i) (ht:S.Tall i)
    (H:S.InnerRim i j p) (hn:¬S.Receive i j p)
    (D:¬ S.Pos i j h k 1 0 2 0) :
    ∃w u:V,∃l n b,S.Pyramid v w u i j h k l n b:=by
  obtain ⟨w,l,n,a,b,e,U⟩:=X.frame.shelter
  have ha:=X.narrow D U
  have he:=X.slope R ht H hn U ha
  subst e
  have hf : ¬ S.Pos i j k h 1 0 2 0:=by
    intro Q
    have :=U.lower Q.swap;linarith
  obtain ⟨u,g,m,c,d,f,W⟩:=X.frame.swap.shelter
  have hc:=X.swap.narrow hf W
  have hg:=X.swap.slope R ht H hn W hc
  subst f
  have hn₁:=U.lower (W.upper W.top.at_corner).swap
  have hn₂:=W.lower (U.upper U.top.at_corner).swap
  have hp:S.level l u=0:=by
    have h₀:=W.eq u
    rw [show S.sl i u=0 from W.top.i0,show S.sl j u=0 from W.top.j0,
      show S.sl g u=0 from W.top.h0,show S.sl h u=0 from W.top.k0] at h₀
    change S.sl l u=0
    rw [U.eq,show S.sl i u=0 from W.top.i0,show S.sl j u=0 from W.top.j0,
      show S.sl h u=0 from W.top.k0]
    linarith only [hn₁,hn₂,h₀]
  have hl:l=g:=by
    rcases W.top.all_rows hp with hh|hh|hh|hh
    · exact (U.top.ih hh.symm).elim
    · exact (U.top.jh hh.symm).elim
    · exact hh
    have hy:=U.slope.1;rw [hh,X.frame.h0] at hy
    have :=U.width;omega
  subst g
  have h₀:a=1-n:=by omega
  subst a;exact ⟨w,u,l,n,b,U,W.top⟩

end Blank

end Oda.Concrete.Smooth

