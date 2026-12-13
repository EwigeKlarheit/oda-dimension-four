import K186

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
variable (B:S.Bend v w i j h k g l r 1 0 (r-1) 0)
include B
omit [Fintype I] in
theorem end_formula (x:L4) : S.sl g x=1-S.sl j x+r*S.sl l x-S.sl h x := by
  have := B.fromTop x;linear_combination this

theorem paired_board :
    ∃(f:I) (A C E R:ℤ), f≠i ∧ f≠j ∧ f≠g ∧ f≠k ∧ f≠l ∧ f≠h ∧ 1≤A ∧
      (∀x:L4, S.sl k x+S.sl f x=A+C*S.sl j x+E*S.sl l x+R*S.sl h x) ∧
      ∀e, S.brim l h e → e=j ∨ e=k ∨ e=f ∨ e=g := by
  obtain ⟨u,N,_⟩:= B.bottom
  have M:S.Board u j k l h:=N.switch.swap.rotate.swap
  have T:S.Board w g k l h:=B.top.switch.swap.rotate.swap
  obtain ⟨w',A,f,ha,U,hk,hf,he,_⟩:=M.next_j
  let C:=S.speed u (S.row f) j
  let E:=S.speed u (S.row f) l
  let R:=S.speed u (S.row f) h
  have H (x:L4) : S.sl k x+S.sl f x=A+C*S.sl j x+E*S.sl l x+R*S.sl h x := by
    rw [M.row_sl f x,hf,he];unfold C E R;ring
  have hg:S.level g w'=1 := by
    change S.sl g w'.val=1
    rw [B.end_formula,show S.sl j w'.val=0 from U.i0,show S.sl l w'.val=0 from U.h0,
      show S.sl h w'.val=0 from U.k0];ring
  have hg':S.sl g (S.firstSite w' j)=0 := by
    rw [B.end_formula,S.first_main U.i0,S.first_kept U.h0 U.ih.symm,
      S.first_kept U.k0 U.ik.symm];ring
  obtain ⟨y,Y,_⟩:=U.adjacent hg hg'
  have Q:S.Quad u w w' y j k l h f g 1 A C :=
    ⟨M,T,U,Y,by decide,fun d hl hh=>by rw [B.end_formula,hl,hh];ring,
      fun d hl hh=>by have := H d;rw [hl,hh,mul_zero,mul_zero] at this;omega⟩
  have fi:f≠i := by
    rintro rfl
    have hu:=B.side w'.val
    rw [show S.sl l w'.val=0 from U.h0,show S.sl h w'.val=0 from U.k0,
      show S.sl f w'.val=0 from U.j0,zero_mul] at hu;omega
  exact ⟨f,A,C,E,R,fi,U.ij.symm,Y.ij.symm,by rintro rfl;have := U.j0;omega,
    U.jh,U.jk,ha,H,fun _ h=>Q.brim h⟩
end Bend

end Oda.Concrete.Smooth

