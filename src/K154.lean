import K153

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Shelf
variable {H:ℤ} (R:S.Shelf v y₁ w i j h k g l H n a b c d')
include R
theorem triangle_peak (hc:c= -1) :
    0<H+n*d'+b ∧ 0≤H-n+a*(1+d')+b := by
  have M:=R.top.north
  have hj:S.level j y₁=1 := by
    have := R.top.plane y₁.val
    rw [show S.sl g y₁.val=0 from M.j0,show S.sl h y₁.val=0 from M.h0,
      show S.sl k y₁.val=0 from M.k0,mul_zero,mul_zero] at this
    change S.sl j y₁.val=1;omega
  have ht:S.sl j (S.firstSite y₁ h)=0 := by
    have := R.top.plane (S.firstSite y₁ h)
    rw [S.first_main M.h0,S.first_kept M.j0 M.jh,S.first_kept M.k0 M.hk.symm,
      mul_zero,mul_one,hc] at this;omega
  obtain ⟨u,N,_⟩:=M.diagonal.adjacent hj ht
  obtain ⟨x,hx,hk,hg,hj,hi⟩:=N.swap.diagonal.unit
  rw [R.top.plane,hj,hk,hc] at hg
  have hu := (S.sl_iff _).mp hx l
  rw [R.side,hi,hj,hk,show S.sl h x=1+d' by linarith] at hu
  have hp:= S.step_positive M.k0 (show 2≤S.level l y₁ by rw [R.ridge];exact R.height)
  have hg:=R.top.plane (S.firstSite y₁ k)
  rw [S.first_main M.k0,S.first_kept M.j0 M.jk,S.first_kept M.h0 M.hk,mul_one,mul_zero] at hg
  rw [R.side,S.first_main M.k0,S.first_kept M.i0 M.ik,S.first_kept M.h0 M.hk,
      show S.sl j (S.firstSite y₁ k)-1=d' by omega] at hp
  constructor <;> linarith

theorem small_slope (J:S.Jam z i j h k H b c d') : c=0 ∨ d'=1 := by
  rcases J.weak with hc|hc
  · right
    by_contra! he
    have hd : 2≤d' := by have := J.steep;omega
    obtain ⟨h₁,h₂⟩ := R.triangle_peak hc
    have hp : 1≤H+n+a+b := by
      have he' : 0<H+n+a+b := by
        rcases le_total 0 n with hn|hn
        · have h'' : 0<H+n+b := by
            obtain ⟨x,hx,hi,hj,hh,hk⟩:=J.focus
            have := (S.sl_iff _).mp hx l
            rw [R.side,hi,hj,hh,hk] at this;linarith
          apply pos_of_mul_pos_right _ (show 0≤1+d' by omega)
          linear_combination mul_pos (show 0<d' by omega) h'' + h₂ + 2*hn
        apply pos_of_mul_pos_right _ (show 0≤1+d' by omega)
        linear_combination mul_pos (show 0<d' by omega) h₁ + h₂ +
          mul_nonneg (show 0≤(d'-2)*(d'+1) by nlinarith) (show 0≤ -n by omega)
      omega
    obtain ⟨y,hi,hj,hh,hk⟩:=R.top.base.site 1 2 1 1
    have hl : 0≤S.sl l y := by rw [R.side,hi,hj,hh,hk];linarith
    have hg : 0≤S.sl g y := by rw [R.top.plane,hj,hh,hk];linarith
    refine J.one (by omega) ⟨y,low_criterion hk ?_,hi,hj,hh,hk⟩
    intro f hf
    rcases (R.wedge hc).rims hf with rfl|rfl|rfl|he <;> try omega
    rcases R.rim he with rfl|rfl|rfl|rfl <;> omega
  exact .inl hc
end Shelf

end Oda.Concrete.Smooth

