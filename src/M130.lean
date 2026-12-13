import M129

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


def shelf (S:Smooth V I) (i j:I) (t:ℤ):Set L4:=S.plank i j t 0 ∪ S.plank i j t 1

omit [Fintype I] in
theorem Orders.floor (O:Orders (S.shelf i j t) U r F): Orders (S.plank i j t 0) U r F:=O.narrow
    (show S.plank i j t 0 ⊆ S.shelf i j t from Set.subset_union_left)

namespace Triangle
variable (Y:S.Triangle v v₁ v₂ i k g h j 1 0 c)
include Y

theorem toggled (H:Rise (S.plank i j 0 0) U r) (K:Rise (S.plank i j 1 0) U s)
    (O:Orders (S.shelf i j 0) U r F) (P:Orders (S.shelf i j 1) U s (-F)):
    Toggles U r v.val (v.val+S.step v k):=by
  have ha:=Y.axis K P.floor
  obtain ⟨x,hx,hu⟩:=H.bot
  obtain ⟨y,hy,hv⟩:=H.top
  intro h
  change U v≤r ↔ U (S.firstSite v k)≤r at h
  have hb (x:L4) (hx:x∈S.plank i j 0 0):U x≤r ↔ U v≤r:=by
    rcases Y.edge_labels O.floor ha.le hx with hh|hh
    · exact hh
    exact hh.trans h.symm
  exact hv.not_ge ((hb y hy).mpr ((hb x hx).mp hu))

theorem first_floor : S.firstSite v i∈S.plank i j 1 0:=
  ⟨S.unit_site v i,S.first_main Y.frame.i0,S.first_kept Y.frame.j0 Y.frame.ij.symm⟩

theorem near_pair : v.val∈S.plank i j 0 0 ∧ v.val+S.step v k∈S.plank i j 0 0:=
  ⟨⟨one_site.mpr (vertex v),Y.frame.i0,Y.frame.j0⟩,S.unit_site v k,
    S.first_kept Y.frame.i0 Y.frame.ik,S.first_kept Y.frame.j0 Y.frame.jk⟩

end Triangle

end Oda.Concrete.Smooth

