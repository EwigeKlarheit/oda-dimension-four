import M121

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

variable {a b c d e f g p q z : L4} {m:ℤ}

variable {F' : Tone} {b l : Bool}

variable {g:I} {v₁ v₂:V} {c d a n:ℤ}

namespace Triangle
variable (Y:S.Triangle v v₁ v₂ i k g h j 1 d c)
include Y

variable {D:Swing (S.plank i j 0 0) U r F b} (M:Backed D v h k)
    (O:Orders (S.plank i j 0 0) U r F) (P:Orders (S.plank i j 1 0) U s (-F)) (hd:1≤d)
include M O P hd


theorem drops_tips (J:Swing (S.plank i j 1 0) U s (-F) l) (H:Carries J) :
    1≤S.sl h (J.which b):=by
  have he:0≤S.sl h (J.which b):=(S.sl_iff _).mp J.isTip.1.1 _
  have hn:J.which b≠S.firstSite v i:=by
    obtain ⟨h₁,h₂⟩:=Y.different M O P hd J H
    unfold Swing.which;split <;>assumption
  exact Int.add_one_le_of_lt (he.lt_of_ne (fun h'=>hn (Y.field J.isTip.1 h'.symm)))

theorem first_pair (J:∀l,Swing (S.plank i j 1 0) U s (-F) l) :
    ∃p,p∈S.plank i j 1 0 ∧ p+D.step∈S.plank i j 1 0 ∧ S.sl h p=1 ∧
      SignedAt U s b p ∧ SignedAt U s b (p+D.step):=by
  have hh:=S.first_kept M.h0 M.ih.symm
  have hp:S.firstSite v i ∈ S.plank i j 1 0:=
    ⟨S.unit_site v i,S.first_main M.i0,S.first_kept M.j0 M.ij.symm⟩
  have hz:=(M.stand M.tie hp hh).side ((J b).rise (S.finite_plank i j 1 0)) (D.orders P)
  let E':Set L4:={x|x∈S.plank i j 1 0 ∧ S.sl h x=1 ∧ SignedAt U s b x}
  have hw (a:ℤ) (ha:0≤a) (hb:a≤d):S.firstSite v i+S.step v h+a • S.step v k∈E':=by
    refine ⟨Y.near ha hb,?_,?_⟩
    · rw[S.sl_shift,S.sl_add,hh,S.coeff_unit M.h0,S.coeff_zero M.h0 M.hk];ring
    have he:=Y.row_sign M O P hd ha hb
    unfold SignedAt at hz ⊢;split at hz <;>simpa only [*,if_true,if_false,Bool.false_eq_true,
      ←not_le,he] using hz
  obtain ⟨p,hp,hq⟩:=M.orient (A:=E') (S.firstSite v i+S.step v h) (by
    rintro _ (rfl|rfl)
    · simpa using hw 0 le_rfl (by omega)
    simpa using hw 1 (by decide) hd)
  exact ⟨p,hp.1,hq.1,hp.2.1,hp.2.2,hq.2.2⟩

end Triangle

end Oda.Concrete.Smooth

