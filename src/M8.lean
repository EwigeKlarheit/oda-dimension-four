import M7

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

omit [Fintype I] in
theorem Fit.extends (F:S.Fit i N T a x) {T':α→ℤ} (he:∀b,T b≤T' b) :
    S.Fit i N T' a x:=⟨F.1,fun b hb=>(F.2 b hb).trans_le (he b)⟩

omit [Fintype I] in
theorem Contact.keep (F:S.Contact i N T a x) {T':α→ℤ}
    (he:∀b,T b≤T' b) (H:S.Bars i N T') : S.Contact i N T' a x:=by
  have hx:=F.fit.extends he
  exact ⟨hx,le_antisymm (F.eq.le.trans (he a)) (H.lower hx)⟩

omit [Fintype I] in
theorem Bars.stretch [Fintype α] (H:S.Bars i N T) (U:α→Prop)
    (e:∀a,U a→∃x,S.Fit i N T a x):
    ∃T':α→ℤ,(∀a,T a≤T' a) ∧ (∀a,¬U a→T' a=T a) ∧ S.Bars i N T' ∧
    ∀a,U a→∃x,S.Contact i N T' a x:=by
  classical
  let D:=fun W:α→ℤ=>(∀a,T a≤W a) ∧ (∀a,¬U a→W a=T a) ∧ S.Bars i N W
  have bd(a):∃m:ℤ,∀W,D W→W a≤m:=by
    by_cases h:U a
    · obtain ⟨x,hx⟩:=e a h
      exact ⟨N a x,fun W hw=>hw.2.2.lower (hx.extends hw.1)⟩
    exact ⟨T a,fun W hw=>(hw.2.1 _ h).le⟩
  choose q hq using bd
  obtain ⟨_,⟨W,hW,rfl⟩,hm⟩:=Int.exists_greatest_of_bdd
    (P:=fun t=>∃W,D W ∧ ∑a,W a=t)
    ⟨∑a,q a,by rintro _ ⟨W,hW,rfl⟩;exact Finset.sum_le_sum (fun a _=>hq a W hW)⟩
    ⟨_,T,⟨fun _=>le_rfl,fun _ _=>rfl,H⟩,rfl⟩
  refine ⟨W,hW.1,hW.2.1,hW.2.2,?_⟩
  intro a ha
  let c:=fun l=>W l+if l=a then 1 else 0
  have hc:¬S.Bars i N c:=by
    intro ht
    have hh:D c:=by
      refine ⟨fun l=>?_,fun l hl=>?_,ht⟩
      · have :=hW.1 l;unfold c;split <;> omega
      rw [show c l=W l+_ from rfl,if_neg (show l≠a from fun e=>hl (e.symm ▸ ha)),
        add_zero,hW.2.1 l hl]
    have hs:=hm _ ⟨c,hh,rfl⟩
    simp [c,Finset.sum_add_distrib] at hs
  unfold Bars at hc
  push Not at hc
  obtain ⟨x,hx,h⟩:=hc
  have hf:S.Fit i N W a x:=⟨hx,by intro l hl;simpa [c,hl] using h l⟩
  have hh:=hW.2.2.lower hf
  have ha':=h a
  simp only [c,if_true] at ha'
  exact ⟨x,hf,by omega⟩

end Oda.Concrete.Smooth

