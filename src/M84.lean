import M83

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

open Label Oda.Concrete.Planar Walls

def deck (S:Smooth V I) (i:I) (t:ℤ):Set L4:={x|Site V 1 x ∧ S.sl i x=t}

omit [Fintype I] in
theorem finite_deck (S:Smooth V I) (i:I) (t:ℤ):(S.deck i t).Finite:=
  (finitely_many V).subset (fun _ hx=>one_site.mp hx.1)

namespace Board
variable (M:S.Board v i j h k)
include M

theorem formula (x:L4) : x=v.val+S.sl i x • S.step v i+S.sl j x • S.step v j+
    S.sl h x • S.step v h+S.sl k x • S.step v k:=by
  apply S.sl_ext v;intro l hl
  rw[S.sl_shift,S.sl_shift,S.sl_shift,S.sl_shift,show S.sl l v=0 from hl]
  rcases M.all_rows hl with rfl|rfl|rfl|rfl
  · rw[S.coeff_unit M.i0,S.coeff_zero M.i0 M.ij,S.coeff_zero M.i0 M.ih,S.coeff_zero M.i0 M.ik];ring
  · rw[S.coeff_unit M.j0,S.coeff_zero M.j0 M.ij.symm,S.coeff_zero M.j0 M.jh,S.coeff_zero M.j0 M.jk];ring
  · rw[S.coeff_unit M.h0,S.coeff_zero M.h0 M.ih.symm,S.coeff_zero M.h0 M.jh.symm,S.coeff_zero M.h0 M.hk];ring
  · rw[S.coeff_unit M.k0,S.coeff_zero M.k0 M.ik.symm,S.coeff_zero M.k0 M.jk.symm,
      S.coeff_zero M.k0 M.hk.symm];ring

theorem pitch (Q:Tone) (x:L4) :
    Q x=Q v+S.sl i x*Q (S.step v i)+S.sl j x*Q (S.step v j)+
      S.sl h x*Q (S.step v h)+S.sl k x*Q (S.step v k):=by
  have ht:=congrArg Q (M.formula x)
  simp only [map_add,map_zsmul] at ht
  simpa only [zsmul_eq_mul] using ht
end Board

end Oda.Concrete.Smooth

