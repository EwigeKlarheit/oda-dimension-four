import P24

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

omit K in
theorem left_sign {l : ℝ} (fr : S.FreeTone i (asTone H) (-asTone J) F)
    (strict : ∀ x∈S.zoneSites z i (B a), F x<F (X a))
    (other : ∀ b, b≠a → F (X b)<F (X a))
    (height : ∀b, H (X a)≤H (X b))
    (turn : Turns (S.zoneSites z i (B a)) (asTone H) (asTone H (X a))
      (tip F (asTone H) l))
    (hm : Summit (S.zoneSites z i (!B a)) (-(tip F (asTone H) l)) x) :
    ¬ D x := by
  intro h
  have loud : S.Loud i (tip F (asTone H) l) := by
    simpa only [braid_one] using fr.loud one_ne_zero l
  obtain ⟨b,hb⟩ := M _ loud x hm h
  have hn : b≠a := by rintro rfl;exact hb.false
  have hlt := other b hn
  have hl : 0 < l := by
    by_contra! bad
    have he := mul_le_mul_of_nonpos_left
      (show asTone H (X a)≤asTone H (X b) from Int.cast_le.mpr (height b)) bad
    rw [tip_at,tip_at] at hb
    linarith only [he,hb,hlt]
  obtain ⟨y,hy,he⟩ := turn.2
  exact (A.tone_reach R hb hy).not_ge
    (add_le_add (strict y hy.1).le (mul_le_mul_of_nonneg_left he hl.le))

omit M A R [Fintype α] [Fintype I] in
theorem right_sign {l : ℝ}
    (turn : Turns (S.zoneSites z i (B a)) (asTone H) (asTone H (X a))
      (tip (-asTone J) (asTone H) l))
    (hm : Summit (S.zoneSites z i (!B a)) (-(tip (-asTone J) (asTone H) l)) x) :
    D x := by
  obtain ⟨y,hy,he⟩ := turn.1
  obtain ⟨z₁,hz₁,hz⟩ := K.low
  have hu := K.upper y hy.1 (Int.cast_lt.mp he)
  have hn := le_of_not_gt (fun h=>hz.not_ge (K.upper _ hz₁ h))
  have hl : 0<l := by
    by_contra! bad
    have h := hy.2 z₁ hz₁
    rw [tip_at,tip_at,AddMonoidHom.neg_apply,AddMonoidHom.neg_apply] at h
    have hg : asTone J z₁ < asTone J y := Int.cast_lt.mpr (hz.trans_le hu)
    have hh := mul_le_mul_of_nonpos_left
      ((show asTone H z₁≤asTone H (X a) from Int.cast_le.mpr hn).trans he.le) bad
    linarith only [h,hg,hh]
  by_contra bad
  obtain ⟨p,hp,hq⟩ := K.minus
  have hj := (K.pos x hm.1 bad).2.trans (K.neg p hp hq).2
  have hh := (K.neg p hp hq).1.trans (K.pos x hm.1 bad).1
  have h := hm.2 _ hp
  simp only [AddMonoidHom.neg_apply,tip_at] at h
  have hr : asTone J x≤asTone J p := Int.cast_le.mpr hj
  have hs : asTone H p≤asTone H x := Int.cast_le.mpr hh
  rcases K.gap p hp hq x hm.1 bad with hg|hg
  · have hv : asTone H p<asTone H x := Int.cast_lt.mpr hg
    linarith only [h,hr,mul_lt_mul_of_pos_left hv hl]
  have hv : asTone J x<asTone J p := Int.cast_lt.mpr hg
  linarith only [h,hv,mul_le_mul_of_nonneg_left hs hl.le]

end Tests39

end Oda.Concrete.Smooth
