import P25

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

variable {α : Type*} [Fintype α] {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {a b : α} {β : Bool} {F G : Tone}

namespace Tests39
variable {D : L4 → Prop} {τ : ℤ}

variable (A : S.Team z i B N T X) (R : S.Outside z i)
  (K : Gate S z i (B a) H J (X a) τ D)
  (M : Away S z i B X a D)
include A R K M

def ZoneCap (A : Set L4) (F : Tone) (o : L4) := {x∈A | F o≤F x}

structure ConflictAt (S : Smooth V I) (z : L4) (i : I) (B : α → Bool) (X : α → L4) (a : α)
    (W F G : Tone) (r s : ℝ) : Prop where
  loud : S.Loud i F
  higher : ∃ b, F (X a)<F (X b)
  top : Turns (S.zoneSites z i (B a)) W r F
  bot : Turns (S.zoneSites z i (!B a)) W s (-F)
  along : Orders (ZoneCap (S.zoneSites z i (B a)) F (X a)) W r G
  across : Orders (S.zoneSites z i (!B a)) W s (-G)

omit R A K M [Fintype α] [Fintype I] in
theorem mixed_loud {l t : ℝ} (ht : t < 1)
    (fr : S.FreeTone i (asTone H) (-asTone J) F) :
    S.Loud i (tip (braid F (-asTone J) t) (asTone H) l) := by
  have eq : braid F (-asTone J) t = braid (-asTone J) F (1-t) := by
    apply AddMonoidHom.ext
    intro x
    rw [braid_at,braid_at];ring
  rw [eq]
  exact fr.loud (sub_pos.mpr ht).ne' l

omit M in
theorem compare {l t : ℝ} (ht : t∈Set.Ioo (0:ℝ) 1)
    (strict : ∀ x∈S.zoneSites z i (B a), F x<F (X a))
    (turn : Turns (S.zoneSites z i (B a)) (asTone H) (asTone H (X a))
      (tip (braid F (-asTone J) t) (asTone H) l))
    (higher : ∃ b, tip (braid F (-asTone J) t) (asTone H) l (X a)
                     < tip (braid F (-asTone J) t) (asTone H) l (X b)) :
    ∀ x ∈ ZoneCap (S.zoneSites z i (B a)) (tip (braid F (-asTone J) t) (asTone H) l) (X a),
      H x ≤ H (X a) → J x < J (X a) := by
  have base (x) (hx : x∈S.zoneSites z i (B a)) (h : J (X a)≤J x) :
      braid F (-asTone J) t x < braid F (-asTone J) t (X a) := by
    rw [braid_at,braid_at,AddMonoidHom.neg_apply,AddMonoidHom.neg_apply]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (strict _ hx) (sub_pos.mpr ht.2))
      (mul_le_mul_of_nonneg_left (neg_le_neg (Int.cast_le.mpr h)) ht.1.le)
  obtain ⟨y,hy,hh⟩ := turn.1
  obtain ⟨b,hb⟩ := higher
  have hl : 0<l := by
    by_contra! bad
    have h₁ := base y hy.1 (K.upper _ hy.1 (Int.cast_lt.mp hh))
    have h₂ := mul_le_mul_of_nonpos_left hh.le bad
    exact (A.tone_reach R hb hy).not_ge (add_le_add h₁.le h₂)
  intro x hx hs
  by_contra! h
  exact hx.2.not_gt (add_lt_add_of_lt_of_le (base x hx.1 h)
    (mul_le_mul_of_nonneg_left (Int.cast_le.mpr hs) hl.le))

end Tests39

end Oda.Concrete.Smooth
