import M113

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


theorem Orders.paired (P:Orders E U s (-F)) (hx:x∈E) (hy:y∈E)
    (hu:U x≤U y) (hf:F x≤F y) : U x≤s ↔ U y≤s:=by
  refine ⟨fun hz=>le_of_not_gt fun h=>?_,fun hz=>hu.trans hz⟩
  have he:=P y ⟨hy,h⟩ x ⟨hx,hz⟩
  rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_lt_neg_iff] at he
  exact he.not_ge hf

theorem Swing.wall {C:Set L4} (D:Swing A U r F b) (L:A⊆C) (O:Orders C U r F) (P:Orders E U s (-F))
    (hx:x∈E) (hm:x+f∈E) (hn:x+f+D.step∈E) (hd:D.hi+f∈C):
    (U x≤s ↔ U (x+f)≤s) ∧ (U x≤s ↔ U (x+f+D.step)≤s):=by
  have ha:=P.paired hm hn (by rw [map_add U (x+f)];exact le_add_of_nonneg_right D.inc.le)
    (by rw [map_add F (x+f)];exact le_add_of_nonneg_right (D.inc' (fun a ha b hb=>O a ⟨L ha.1,ha.2⟩ b ⟨L hb.1,hb.2⟩)).le)
  suffices hb : U x≤s ↔ U (x+f)≤s from ⟨hb,hb.trans ha⟩
  constructor
  · intro hb;by_contra! hh
    have ht:=P _ ⟨hn,lt_of_not_ge (mt ha.mpr hh.not_ge)⟩ _ ⟨hx,hb⟩
    simp only [AddMonoidHom.neg_apply,map_add] at ht
    rw[map_add] at hh
    have hz:=O _ ⟨hd,show r<U (D.hi+f) by rw [map_add];linarith only [hh,hb,D.up]⟩ _ ⟨L D.low.1,D.cut⟩
    rw [map_add] at hz
    rw [Swing.step,map_sub] at ht
    linarith only [ht,hz]
  intro hb;by_contra! hh
  have ht:=P _ ⟨hx,hh⟩ _ ⟨hm,hb⟩
  simp only [AddMonoidHom.neg_apply,map_add] at ht
  have hu:=ha.mp hb
  simp only [map_add,Swing.step,map_sub] at hu
  have hz:=O _ ⟨L D.high.1,D.up⟩ _ ⟨hd,show U (D.hi+f)≤r by
    rw[map_add];linarith only [hu,hh,D.cut]⟩
  rw[map_add] at hz
  linarith only [ht,hz]

end Oda.Concrete.Smooth

