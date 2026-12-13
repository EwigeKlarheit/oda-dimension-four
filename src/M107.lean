import M106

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

namespace Crest
variable (M:S.Crest v i j h k Q)
include M

theorem anchor (ht:t=0 ∨ t=1):
    ∃x∈S.plank i j t 0,Q x=Q v+t*Q (S.step v i):=by
  rcases ht with rfl|rfl
  · exact ⟨v,⟨one_site.mpr (vertex v),M.i0,M.j0⟩,by simp⟩
  exact ⟨S.firstSite v i,⟨S.unit_site v i,S.first_main M.i0,S.first_kept M.j0 M.ij.symm⟩,
    by simp[firstSite]⟩

theorem plane_at (hx:x∈S.plank i j t 0) :
    Q x=Q v+t*Q (S.step v i)+S.sl h x*Q (S.step v h)+S.sl k x*Q (S.step v k):=by
  rw[M.pitch Q x,hx.2.1,hx.2.2];ring

theorem drops (ht:t=0 ∨ t=1) (hx:Summit (S.plank i j t 0) Q x):
    S.sl h x=0 ∧ (Q (S.step v k)<0 → S.sl k x=0):=by
  obtain ⟨y,hy,he⟩:=M.anchor ht
  have hh:=hx.2 y hy
  rw [he,M.plane_at hx.1] at hh
  have h₁ (l:I):0≤(S.sl l x:ℝ):=Int.cast_nonneg ((S.sl_iff _).mp hx.1.1 l)
  constructor
  · by_contra he
    have ha:0<(S.sl h x:ℝ):=(h₁ _).lt_of_ne (Ne.symm (Int.cast_ne_zero.mpr he))
    linarith only [hh,mul_neg_of_pos_of_neg ha M.down,
      mul_nonpos_of_nonneg_of_nonpos (h₁ k) M.flat]
  intro hk
  by_contra he
  have ha:0<(S.sl k x:ℝ):=(h₁ _).lt_of_ne (Ne.symm (Int.cast_ne_zero.mpr he))
  linarith only [hh,mul_neg_of_pos_of_neg ha hk,mul_nonpos_of_nonneg_of_nonpos (h₁ h) M.down.le]

theorem tie (ht:t=0 ∨ t=1) (hx:Turns (S.plank i j t 0) U r Q):Q (S.step v k)=0:=by
  obtain ⟨⟨x,hx,ha⟩,y,hy,hb⟩:=hx
  refine M.flat.eq_of_not_lt fun hk=>?_
  have he:=M.eq (hx.1.2.1.trans hy.1.2.1.symm) (hx.1.2.2.trans hy.1.2.2.symm)
    ((M.drops ht hx).1.trans (M.drops ht hy).1.symm)
    (((M.drops ht hx).2 hk).trans ((M.drops ht hy).2 hk).symm)
  exact hb.not_gt (he ▸ ha)

end Crest

end Oda.Concrete.Smooth

