import J69

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}


namespace Twin
variable (T : S.Twin z i j l b) (M : S.Board v i j h k)
include T

include M

theorem down_end (hf : S.bandFee i h k 2=1) (hk : bump S i k 2=0) :
    ∃ x ∈ S.plank i j 1 0, S.sl h x=1 ∧ S.sl k x=0 := by
  obtain ⟨x,hx,hi,_,ha,hb,he,hn⟩ := M.swap.second_fee T.hd
  rw [S.fee_sym] at hb he
  obtain ⟨y,hy,hy₁,hy₂⟩ := reach_first M.i0 hn hx hi.ge
  refine ⟨y,⟨hy,hy₁,(hy₂ j M.j0 M.ij.symm).trans (he hf)⟩,?_,(hy₂ k M.k0 M.ik.symm).trans
    (ha.trans hk)⟩
  rw [hy₂ h M.h0 M.ih.symm];omega

theorem down_unit (hf : S.bandFee i h k 2=1) (hk : bump S i k 2=0)
    (ha : 0 ≤ r) (hb : r ≤ 1+b) : S.unitAt i j 1 r h k := by
  obtain ⟨w,N⟩ := T.across M
  obtain ⟨x,hx,h₁,h₂⟩ := T.down_end M hf hk
  obtain ⟨y,hy,h₃,h₄⟩ := T.flip.down_end N hf hk
  have hh := T.add y
  rw [hy.2.1,hy.2.2,mul_one] at hh
  obtain ⟨d,hd,hi,hj,hu,he⟩ := M.nearby hx.1 hy.1 (hx.2.1.trans hy.2.1.symm)
    (h₁.trans h₃.symm) (h₂.trans h₄.symm) (hx.2.2.trans_le ha) (by omega)
  exact ⟨d,⟨hd,hi.trans hx.2.1,hj⟩,hu.trans h₁,he.trans h₂⟩

end Twin

end Oda.Concrete.Smooth

