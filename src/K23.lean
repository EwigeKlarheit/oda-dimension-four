import K22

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

theorem bottom : ∃ u, S.Board u l j h k ∧ S.level i u=1 := by
  have hf : S.sl j (S.firstSite w g)=0 := by
    have he := B.high (S.firstSite w g)
    have ha := B.side (S.firstSite w g)
    rw [S.first_kept B.top.i0 B.top.ij,S.first_kept B.top.h0 B.top.jh.symm,
      S.first_kept B.top.k0 B.top.jk.symm,mul_zero,mul_zero] at ha
    rw [S.first_main B.top.j0,S.first_kept B.top.h0 B.top.jh.symm,
      S.first_kept B.top.k0 B.top.jk.symm,show S.sl i (S.firstSite w g)=1 by omega,
      sub_self,mul_zero,mul_zero,mul_zero] at he;omega
  obtain ⟨u,N,hu,_⟩ := B.top.switch.adjacent B.second hf
  refine ⟨u,N.switch,?_⟩
  have h₁ := B.side u.val
  rw [show S.sl l u.val=0 from N.j0,show S.sl h u.val=0 from N.h0,
    show S.sl k u.val=0 from N.k0,mul_zero,mul_zero] at h₁
  change S.sl i u.val=1;omega

theorem coeff : -1≤a ∧ -1≤c-r*a := by
  obtain ⟨x,hx,hh,hg,hl,hk⟩ := B.top.diagonal.unit
  have he := B.side x
  rw [hl,hh,hk,mul_one,mul_zero] at he
  have hf := B.high x
  rw [hg,hh,hk,mul_one,mul_zero,show 1-S.sl i x= -a by omega,mul_neg] at hf
  have := (S.sl_iff _).mp hx i
  have := (S.sl_iff _).mp hx j
  omega

theorem north : ∃ u, S.Board u i g h k ∧ S.level j u=1+r := by
  have hf : S.sl i (S.firstSite w l)=0 := by
    have ha := B.side (S.firstSite w l)
    rw [S.first_main B.top.i0,S.first_kept B.top.h0 B.top.ih.symm,
      S.first_kept B.top.k0 B.top.ik.symm,mul_zero,mul_zero] at ha;omega
  obtain ⟨u,N,_,_⟩ := B.top.adjacent B.first hf
  refine ⟨u,N,?_⟩
  have h₁ := B.high u.val
  rw [show S.sl g u.val=0 from N.j0,show S.sl h u.val=0 from N.h0,
    show S.sl k u.val=0 from N.k0,show S.sl i u.val=0 from N.i0,
    sub_zero,mul_one,mul_zero,mul_zero] at h₁
  change S.sl j u.val=1+r;omega

end Bend

end Oda.Concrete.Smooth

