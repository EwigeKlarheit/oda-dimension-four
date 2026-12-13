import J79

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

theorem first_pair (ha : 0 ≤ r) (hb : r ≤ 1+b) :
    ∃ x ∈ S.plank i j 1 r, S.sl h x=0 ∧ S.sl k x=0 := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := T.choice M (t:=1) (r:=r) (.inl rfl) ha (by omega)
  rw [S.fee_one] at hk
  have hl : S.sl h x=0 := by simpa [bump] using hh
  exact ⟨x,⟨hx,hi,hj⟩,hl,by omega⟩

theorem follows (ha : 1 ≤ r) (hb : r ≤ b)
    (hx : x ∈ S.plank i j 1 r) (hh : S.sl h x=0) (hk : S.sl k x=0)
    {e : I} (he : S.sl e x=0) : S.sl e (S.firstSite v i)=0 := by
  have go (s : ℤ) (h₁ : 0 ≤ s) (h₂ : s ≤ 1+b) :
      0 ≤ S.sl e x - (s-r)*S.row e (S.step v j) := by
    obtain ⟨y,hy,hyh,hyk⟩ := T.first_pair M h₁ h₂
    have hy' := (S.sl_iff _).mp hy.1 e
    have eq := M.tandem (hy.2.1.trans hx.2.1.symm) (hyh.trans hh.symm) (hyk.trans hk.symm)
    rw [eq,S.sl_shift,hy.2.2,hx.2.2] at hy'
    exact hy'
  have he' : S.row e (S.step v j)=0 := by
    have h₁ := go (r-1) (by omega) (by omega)
    have h₂ := go (r+1) (by omega) (by omega)
    rw [show r-1-r = -1 by omega,neg_one_mul] at h₁
    rw [show r+1-r=1 by omega,one_mul] at h₂;omega
  have h₁ := M.tandem ((S.first_main M.i0).trans hx.2.1.symm)
    ((S.first_kept M.h0 M.ih.symm).trans hh.symm)
    ((S.first_kept M.k0 M.ik.symm).trans hk.symm)
  rw [h₁,S.sl_shift,he',mul_zero,sub_zero,he]

end Twin

end Oda.Concrete.Smooth

