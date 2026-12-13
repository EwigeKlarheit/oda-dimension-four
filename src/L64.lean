import L63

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

theorem Board.recover_triangle (M:S.Board v i j h k)
    (he:∀x,S.sl g x=1-S.sl i x-S.sl j x+c*S.sl h x+d'*S.sl k x) :
    ∃u w:V,S.Triangle v u w i j g h k 1 c d' :=by
  have hg:S.level g v=1:=by
    change S.sl g v=1
    rw [he,show S.sl i v=0 from M.i0,show S.sl j v=0 from M.j0,
      show S.sl h v=0 from M.h0,show S.sl k v=0 from M.k0];ring
  obtain ⟨l,a,b,u,w,T⟩:=M.triangle_of_missing (by
    rintro ⟨x,hx,xi,xj,xh,xk⟩
    have h₀:=(S.sl_iff _).mp hx g
    rw [he,xi,xj,xh,xk,mul_zero,mul_zero] at h₀;omega)
  have h₁:S.level g u=0:=by
    change S.sl g u=0
    rw [he,show S.sl i u=1 from T.on_i,show S.sl j u=0 from T.east.j0,
      show S.sl h u=0 from T.east.h0,show S.sl k u=0 from T.east.k0];ring
  have hl:g=l:=(T.east.all_rows h₁).resolve_right (by
    rintro (he|he|he)
    · rw [he,M.j0] at hg;omega
    · rw [he,M.h0] at hg;omega
    rw [he,M.k0] at hg;omega)
  subst l;exact ⟨_,_,M,T.east,T.north,T.on_i,T.on_j,he⟩

end Oda.Concrete.Smooth

