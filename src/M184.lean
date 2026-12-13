import M183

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
variable (Y:S.Triangle v v₁ v₂ i k g h j 1 0 c)
include Y

theorem toggled_floor (H:Rise (S.plank i j 0 0) U r) (K:Rise (S.plank i j 1 0) U s)
    (O:Orders (S.plank i j 0 0) U r F) (P:Orders (S.plank i j 1 0) U s (-F)):
    Toggles U r v.val (v.val+S.step v k):=by
  have ha:=Y.axis K P
  obtain ⟨x,hx,hu⟩:=H.bot
  obtain ⟨y,hy,hv⟩:=H.top
  intro h
  change U v≤r ↔ U (S.firstSite v k)≤r at h
  have hb (x:L4) (hx:x∈S.plank i j 0 0):U x≤r ↔ U v≤r:=by
    rcases Y.edge_labels O ha.le hx with hh|hh
    · exact hh
    exact hh.trans h.symm
  exact hv.not_ge ((hb y hy).mpr ((hb x hx).mp hu))



variable (H:Rise (S.plank i j 0 0) U r) (K:Rise (S.plank i j 1 0) U s)
    (O:Orders (S.plank i j 0 0) U r F) (P:Orders (S.plank i j 1 0) U s (-F))
include H K O P


theorem jump_floor : |U (S.step v h)| < |U (S.step v k)|:=by
  obtain ⟨hv,hk⟩:=Y.near_pair
  have hh:v.val+S.step v h∈S.plank i j 0 0:=
    ⟨S.unit_site v h,S.first_kept Y.frame.i0 Y.frame.ih,S.first_kept Y.frame.j0 Y.frame.jh⟩
  have hs:v.val+S.step v k+S.step v h∈S.plank i j 0 0:=by
    rw[add_right_comm]
    simpa using Y.spray (t:=0) (a:=1) le_rfl (by decide) (by decide)
  exact (Y.toggled_floor H K O P).slide O (Y.axis K P).le hv hk hh hs

theorem side_quiet (N:¬Dovetail (S.shelf i j 0) (S.shelf i j 1) U r s) (hc:1≤c) :
    (U (S.firstSite v i)≤s ↔ U (S.firstSite v i+S.step v j)≤s) ∧
    (U (S.firstSite v i)≤s ↔ U (S.firstSite v i+S.step v j+S.step v k)≤s):=by
  have hh:v.val+S.step v k+S.step v j∈S.shelf i j 0:=by
    rw[add_right_comm]
    have hu:v.val+S.step v j+S.step v k∈S.plank i h 0 0:=by
      simpa using Y.swap.spray (t:=0) (a:=1) le_rfl (by decide) (by omega)
    exact .inr ⟨hu.1,hu.2.1,by
      rw[S.sl_add,S.coeff_zero Y.frame.j0 Y.frame.jk,sub_zero];exact S.first_main Y.frame.j0⟩
  have hw (a:ℤ) (ha:0≤a) (hb:a≤c):S.firstSite v i+S.step v j+a • S.step v k∈S.shelf i j 1:=by
    have hu:=Y.swap.near ha hb
    exact .inr ⟨hu.1,hu.2.1,by
      rw[S.sl_shift,S.sl_add,S.first_kept Y.frame.j0 Y.frame.ij.symm,
        S.coeff_zero Y.frame.j0 Y.frame.jk,S.coeff_unit Y.frame.j0];ring⟩
  exact (Y.toggled_floor H K O P).full_quiet N (.inl Y.near_pair.1) (.inl Y.near_pair.2) hh
    (.inl Y.first_floor) (by simpa using hw 0 le_rfl (by omega))
    (by simpa using hw 1 (by decide) hc)

end Triangle

theorem Triangle.scion_quiet (Y:S.Triangle v v₁ v₂ i k g h j 1 0 c)
    (H:Rise (S.plank i j 0 0) U r) (K:Rise (S.plank i j 1 0) U s)
    (O:Orders (S.plank i j 0 0) U r F) (P:Orders (S.plank i j 1 0) U s (-F)) (N:¬Dovetail (S.shelf i j 0) (S.shelf i j 1) U r s) (hc:1≤c) (ht:t=0 ∨ t=1):
    U (S.firstSite v i)≤s ↔ U (S.scion v i j k t)≤s:=by
  have he:=Y.side_quiet H K O P N hc
  rcases ht with rfl|rfl
  · simpa [scion] using he.1
  simpa [scion] using he.2

end Oda.Concrete.Smooth

