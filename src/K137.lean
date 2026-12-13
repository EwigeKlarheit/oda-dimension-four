import K136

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

theorem capped_sides (N:S.Board w i g h k) (hn:¬ S.climb i (fun e=>e=h ∨ e=k))
    (H n:ℤ) (H₀:0<H+n) (he:∀x:L4,S.sl h x=0 → S.sl k x=0 → S.sl g x=H+n*S.sl i x-S.sl j x) :
    ∃ (l:I) (a b:ℤ), (∀d:L4,S.sl l d=1-S.sl i d+a*S.sl h d+b*S.sl k d) ∧
       ∀e,S.brim h k e → e=i ∨ e=j ∨ e=g ∨ e=l := by
  obtain ⟨x,hx,hi,hg,hh,hk⟩ := N.unit
  rw [he x hh hk,hi,mul_one] at hg
  have h₁ : 0<S.sl j x := by omega
  obtain ⟨u,l,a,b,E,P⟩ := M.capped_pair hn hx hi h₁ hh hk
  have hl : S.level l w=1 := by
    change S.sl l w.val=1
    rw [P,show S.sl i w.val=0 from N.i0,show S.sl h w.val=0 from N.h0,
      show S.sl k w.val=0 from N.k0];ring
  have ht : S.sl l (S.firstSite w i)=0 := by
    rw [P,S.first_main N.i0,S.first_kept N.h0 N.ih.symm,S.first_kept N.k0 N.ik.symm];ring
  obtain ⟨y,Q,_⟩ := N.adjacent hl ht
  have G:S.Quad v u w y i j h k g l 1 H n :=
    ⟨M,E,N,Q,zero_lt_one,fun d dh dk=>by rw [P,dh,dk];ring,he⟩
  exact ⟨l,a,b,P,fun _ hh=>G.brim hh⟩

end Board

end Oda.Concrete.Smooth

