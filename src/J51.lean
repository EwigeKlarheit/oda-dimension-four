import J50

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Board
open Oda.Concrete.Planar
variable {i j h k l : I} {v w : V} {x y d : L4} {t r : ℤ} (M : S.Board v i j h k)
include M

theorem nearby (ha : Site V 1 x) (hb : Site V 1 y)
    (hi : S.sl i x = S.sl i y) (hh : S.sl h x = S.sl h y) (hk : S.sl k x = S.sl k y)
    (hm : S.sl j x ≤ r) (hn : r ≤ S.sl j y) :
    ∃ d, Site V 1 d ∧ S.sl i d = S.sl i x ∧ S.sl j d = r ∧
      S.sl h d = S.sl h x ∧ S.sl k d = S.sl k x := by
  refine ⟨_,S.segment ha hb (M.tandem hi.symm hh.symm hk.symm) (sub_nonneg.mpr hm)
      (by omega),?_⟩
  rw [S.sl_shift,S.sl_shift,S.sl_shift,S.sl_shift,S.coeff_zero M.i0 M.ij,
    S.coeff_zero M.h0 M.jh.symm,S.coeff_zero M.k0 M.jk.symm,S.coeff_unit M.j0]
  simp
end Board

end Oda.Concrete.Smooth

