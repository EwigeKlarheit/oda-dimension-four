import H3

/-! Lattice Helly in the form needed for two intersecting planar sections. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

variable {J : Type*}
namespace Pad
variable (P : Pad) (A : I → Row) (B : J → Row)

def holds (x : L4) := P.site x ∧ ∀ i, 0 ≤ (A i).s x

def body (p : R4) := P.on p ∧ ∀ i, 0 ≤ (A i).r p

def meets (X : Row) : Prop := ∃ p, P.body A p ∧ P.body B p ∧ X.r p = 0

structure Integral : Prop where
  top : ∀ p, P.body A p → ∀ X : Row, ∃ m, P.holds A m ∧ X.r p ≤ (X.s m : ℝ)
  side : ∀ p, P.body A p → ∀ i, (A i).r p = 0 → ∀ X : Row,
    ∃ m, P.holds A m ∧ (A i).s m = 0 ∧ X.r p ≤ (X.s m : ℝ)

theorem several (hb : P.Integral B) {p : R4} (ha : P.body A p) (hp : P.body B p)
    (T : Finset I) (hf : ∀ x, P.holds B x → ∃ i ∈ T, (A i).s x < 0) :
    2 ≤ T.card := by
  obtain ⟨m,hm,_⟩ := hb.top p hp ⟨0,0⟩
  obtain ⟨i,hi,_⟩ := hf m hm
  obtain ⟨n,hn,hn'⟩ := hb.top p hp (A i)
  obtain ⟨j,hj,hj'⟩ := hf n hn
  have hne : i ≠ j := by
    rintro rfl
    have h : (0:ℝ) ≤ (A i).s n := (ha.2 i).trans hn'
    exact hj'.not_ge (by exact_mod_cast h)
  exact Finset.one_lt_card.mpr ⟨i,hi,j,hj,hne⟩

def critical (X : Row) := P.meets A B X ∧ ∃ r, P.site r ∧ X.s r < 0

def blocked (X Y U W : Row) := ∀ x, P.site x →
    0 ≤ X.s x → 0 ≤ Y.s x → 0 ≤ U.s x → 0 ≤ W.s x → False

theorem four [Fintype I] [Fintype J] (ha : P.Integral A) (hb : P.Integral B)
    {p : R4} (hp : P.body A p) (hp' : P.body B p)
    (hn : ¬∃ x, P.holds A x ∧ P.holds B x) :
    ∃ i j k l, P.critical A B (A i) ∧ P.critical A B (A j) ∧
      P.blocked (A i) (A j) (B k) (B l) := by
  classical
  let F : I ⊕ J → Row := Sum.elim A B
  have h0 : P.bars F Finset.univ := by
    intro x hx
    by_contra! h
    exact hn ⟨x,⟨hx,fun i => h (Sum.inl i) (Finset.mem_univ _)⟩,
      hx,fun k => h (Sum.inr k) (Finset.mem_univ _)⟩
  have h1 : ∀ i ∈ Finset.univ, 0 ≤ (F i).r p := by
    rintro (i|k) _
    · exact hp.2 i
    exact hp'.2 k
  obtain ⟨T,ht,ht',he⟩ := P.core F _ (P.trim F _ h0 hp.1 h1)
  have hl : 2 ≤ T.toLeft.card := by
    apply P.several A B hb hp hp'
    intro x hx
    obtain ⟨i|k,hi,hf⟩ := ht' x hx.1
    · exact ⟨i,Finset.mem_toLeft.mpr hi,hf⟩
    exact ((hx.2 k).not_gt hf).elim
  have hr : 2 ≤ T.toRight.card := by
    apply P.several B A ha hp' hp
    intro x hx
    obtain ⟨i|k,hi,hf⟩ := ht' x hx.1
    · exact ((hx.2 i).not_gt hf).elim
    exact ⟨k,Finset.mem_toRight.mpr hi,hf⟩
  have h4 := P.small F T ht' he
  have ht4 := Finset.card_disjSum T.toLeft T.toRight
  rw [Finset.toLeft_disjSum_toRight] at ht4
  have hc (i : I) (hi : i ∈ T.toLeft) : P.critical A B (A i) := by
    have hi' := Finset.mem_toLeft.mp hi
    obtain ⟨q,hq,hq',hz⟩ := (Finset.mem_filter.mp (ht hi')).2
    refine ⟨⟨q,⟨hq,fun j => hq' (Sum.inl j) (Finset.mem_univ _)⟩,
      ⟨hq,fun k => hq' (Sum.inr k) (Finset.mem_univ _)⟩,hz⟩,?_⟩
    obtain ⟨m,hm,hm'⟩ := he _ hi'
    obtain ⟨j,hj,hv⟩ := ht' m hm
    have h : j = Sum.inl i := by by_contra h;exact hv.not_ge (hm' j hj h)
    subst j
    exact ⟨m,hm,hv⟩
  obtain ⟨i,j,_,hi⟩ := Finset.card_eq_two.mp (show T.toLeft.card = 2 by omega)
  obtain ⟨k,l,_,hk⟩ := Finset.card_eq_two.mp (show T.toRight.card = 2 by omega)
  refine ⟨i,j,k,l,hc _ (by simp [hi]),hc _ (by simp [hi]),?_⟩
  intro x hx hI hJ hK hL
  obtain ⟨u|v,hu,hv⟩ := ht' x hx
  · have hu' := Finset.mem_toLeft.mpr hu
    simp only [hi,Finset.mem_insert,Finset.mem_singleton] at hu'
    rcases hu' with rfl|rfl
    · exact hv.not_ge hI
    exact hv.not_ge hJ
  have hu' := Finset.mem_toRight.mpr hu
  simp only [hk,Finset.mem_insert,Finset.mem_singleton] at hu'
  rcases hu' with rfl|rfl
  · exact hv.not_ge hK
  exact hv.not_ge hL

end Pad

end Oda.Concrete.Planar

