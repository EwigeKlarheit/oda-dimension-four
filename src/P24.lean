import P23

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

structure Gate (S : Smooth V I) (z : L4) (i : I) (β : Bool)
    (H J : L4 →+ ℤ) (o : L4) (τ : ℤ) (D : L4 → Prop) : Prop where
  upper : ∀ x∈S.zoneSites z i β, H o < H x → J o ≤ J x
  low : ∃ x∈S.zoneSites z i β, J x < J o
  high : ∃ x∈S.zoneSites z i β, H o < H x
  minus : ∃ y∈S.zoneSites z i (!β), D y
  plus : ∃ y∈S.zoneSites z i (!β), ¬ D y
  neg : ∀ y∈S.zoneSites z i (!β), D y → H y ≤ H o ∧ τ ≤ J y
  pos : ∀ y∈S.zoneSites z i (!β), ¬ D y → H o ≤ H y ∧ J y ≤ τ
  gap : ∀ y∈S.zoneSites z i (!β), D y → ∀ x∈S.zoneSites z i (!β), ¬ D x →
    H y < H x ∨ J x < J y

def Away (S : Smooth V I) (z : L4) (i : I) (B : α → Bool) (X : α → L4) (a : α)
    (D : L4 → Prop) :=
  ∀ F : Tone, S.Loud i F → ∀ y, Summit (S.zoneSites z i (!B a)) (-F) y →
    D y → ∃ b, F (X a) < F (X b)

variable {o : L4} (K : Gate S z i β H J o τ D)
include K

omit [Fintype I] in
theorem rise (one : S.D z i=1) :
    Rise (S.zoneSites z i β) (asTone H) (asTone H o) := by
  obtain ⟨x,hx,hh⟩ := K.high
  obtain ⟨y,hy,hl⟩ := K.low
  exact ⟨zoneSites_finite one _,⟨x,hx,Int.cast_lt.mpr hh⟩,y,hy,
    Int.cast_le.mpr (le_of_not_gt (fun h=>hl.not_ge (K.upper y hy h)))⟩

omit [Fintype I] in
theorem divide (one : S.D z i=1) :
    ∃ W : Tone, ∃ r s : ℝ,
      (∀ x∈S.zoneSites z i β, r < W x ↔ H o < H x) ∧
      (∀ x∈S.zoneSites z i (!β), W x ≤ s ↔ D x) ∧
      Rise (S.zoneSites z i (!β)) W s := by
  have ha := zoneSites_finite one β
  have he := zoneSites_finite one (!β)
  obtain ⟨W,hw⟩ := order (ha.union he) (asTone H) (-(asTone J))
  have aa := ha.subset (show {x∈S.zoneSites z i β | H x ≤ H o} ⊆ S.zoneSites z i β
    from fun _ h=>h.1)
  have ee := he.subset (show {x∈S.zoneSites z i (!β) | D x} ⊆ S.zoneSites z i (!β)
    from fun _ h=>h.1)
  obtain ⟨p,hp,hq⟩ := K.low
  obtain ⟨q,hq',hd⟩ := K.minus
  obtain ⟨x,hx,hx'⟩ := aa.toFinset.exists_max_image W
    ⟨p,aa.mem_toFinset.mpr ⟨hp,le_of_not_gt (fun h=>hq.not_ge (K.upper _ hp h))⟩⟩
  obtain ⟨y,hy,hy'⟩ := ee.toFinset.exists_max_image W
    ⟨q,ee.mem_toFinset.mpr ⟨hq',hd⟩⟩
  obtain ⟨xa,xb⟩ := aa.mem_toFinset.mp hx
  obtain ⟨ya,yb⟩ := ee.mem_toFinset.mp hy
  have split (p : L4) (hp : p ∈ S.zoneSites z i (!β)) : W p ≤ W y ↔ D p := by
    refine ⟨fun h=>?_,fun d=> hy' p (ee.mem_toFinset.mpr ⟨hp,d⟩)⟩
    by_contra hn
    apply h.not_gt
    apply hw y (.inr ya) p (.inr hp)
    rcases lt_or_eq_of_le ((K.neg _ ya yb).1.trans (K.pos _ hp hn).1) with h|h
    · exact .inl (Int.cast_lt.mpr h)
    have hg := (K.gap y ya yb p hp hn).resolve_left h.not_lt
    exact .inr ⟨by rw [asTone_at,asTone_at,h],neg_lt_neg (Int.cast_lt.mpr hg)⟩
  refine ⟨W,W x,W y,?_,split,he,?_,⟨y,ya,le_rfl⟩⟩
  · intro p hp
    refine ⟨fun h=>lt_of_not_ge (fun e=>h.not_ge (hx' p (aa.mem_toFinset.mpr ⟨hp,e⟩))),
      fun h=>hw x (.inl xa) p (.inl hp) (.inl (Int.cast_lt.mpr (xb.trans_lt h)))⟩
  obtain ⟨p,hp,hq⟩ := K.plus
  exact ⟨p,hp,lt_of_not_ge (fun h=>hq ((split p hp).mp h))⟩

end Tests39

end Oda.Concrete.Smooth
