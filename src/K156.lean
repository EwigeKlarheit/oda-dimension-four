import K155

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
theorem roof : ∃u:V, S.Board u l g h k ∧ S.level i u=H := by
  have M:=R.edge
  have hg : S.level g w=1 := by
    change S.sl g w.val=1
    rw [R.top.plane,show S.sl j w.val=0 from M.j0,show S.sl h w.val=0 from M.h0,
      show S.sl k w.val=0 from M.k0];ring
  have ht : S.sl g (S.firstSite w j)=0 := by
    rw [R.top.plane,S.first_main M.j0,S.first_kept M.h0 M.jh.symm,S.first_kept M.k0 M.jk.symm];ring
  obtain ⟨u,N,hj,_⟩:=M.switch.adjacent hg ht
  have he:=R.side u.val
  rw [show S.sl j u.val=1 from hj,show S.sl h u.val=0 from N.h0,
      show S.sl k u.val=0 from N.k0,show S.sl l u.val=0 from N.j0] at he
  exact ⟨u,N.switch,show S.sl i u.val=H by linarith⟩

theorem even (hz:S.Near z i j) (J:S.Jam z i j h k H b c d') (ha:H+n+b-1+a-b*c≤0) :
    5≤H ∧ n=1-H ∧ a=0 ∧ b=0 ∧ d'=1 := by
  obtain ⟨hh,he,hb⟩:=R.narrow hz J ha
  have hn : n=1-H := by omega
  have hu:=R.side (z-0)
  simp only [sl_sub] at hu
  rw [hz.wi,hz.wj,he,hb,hn] at hu
  have h₀:=R.side 0
  rw [he,hb,hn] at h₀
  have hH:5≤H := by linarith only [hu,h₀,hz.high l]
  obtain ⟨u,N,_⟩:=R.roof
  obtain ⟨y,hy,hk,hg,hl,hh⟩:=N.swap.diagonal.unit
  rw [R.top.plane,hh,hk,mul_zero,mul_one] at hg
  rw [R.side,hn,he,hb,show S.sl j y-1=d' by omega] at hl
  have hi := (S.sl_iff _).mp hy i
  refine ⟨hH,hn,he,hb,?_⟩
  have hd:=J.steep
  by_contra! h'
  linarith [mul_nonneg (show 0≤H-1 by omega) (show 0≤d'-2 by omega)]
end Shelf

end Oda.Concrete.Smooth

