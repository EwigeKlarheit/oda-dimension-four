import M82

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

def Conflict (S:Smooth V I) (i:I) (A E:Set L4) (U:Tone) (r s:ℝ) :=
  ∃Q,S.Loud i Q ∧ Turns A U r Q ∧ Turns E U s Q

omit [Fintype I] in
theorem conflict_aux (HA:Rise A U r) (HE:Rise E U s)
    (OA:Orders A U r Q) (OE:Orders E U s (-Q))
    (H:S.FreeTone i U Q F) (h:HE.slope F≤HA.slope F): S.Conflict i A E U r s:=by
  obtain ⟨t,_,l,ha,he⟩:=intersect HA HE ((HA.negative OA).le.trans (HE.positive OE).le) h
  have ht:t≠0:=by
    rintro rfl
    rw [braid_zero] at ha he
    exact (ha.descend OA).not_ge (he.ascend OE).le
  exact ⟨_,H.loud ht l,ha,he⟩

theorem conflict (S:Smooth V I) (i:I)
    (HA:Rise A U r) (HE:Rise E U s)
    (OA:Orders A U r Q) (OE:Orders E U s (-Q)): S.Conflict i A E U r s:=by
  obtain ⟨F,H⟩:=S.free_choice i U Q
  rcases le_total (HE.slope F) (HA.slope F) with h|h
  · exact conflict_aux HA HE OA OE H h
  obtain ⟨f,hf,he,ha⟩:=conflict_aux HE HA OE (by rw[neg_neg];exact OA) H.flip h
  exact ⟨f,hf,ha,he⟩

end Oda.Concrete.Smooth

