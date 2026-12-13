import M184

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


namespace Pillar
variable (H:Pillar A U r x f n) (K:Pillar A U r y f m) (he:y=x+e)
include H K he

theorem smaller (hf:∀q,q∈A→q+e∈A→(U q≤r ↔ U (q+e)≤r)) (hn:n≤m):
    |U e| < |U f|:=by
  obtain ⟨a,ha,hb,hu⟩:=H.2.2.split H.1
  refine hu.spacing rfl (hf _ (H.2.1 a ha hb.le) ?_) (hf _ ?_ ?_)
  · rw [add_right_comm,←he];exact K.2.1 _ ha (by omega)
  · simpa only [add_smul,one_smul,←add_assoc] using H.2.1 (a+1) (by omega) (by omega)
  rw [add_right_comm,add_right_comm x _ e,←he]
  simpa only [add_smul,one_smul,←add_assoc] using K.2.1 (a+1) (by omega) (by omega)

theorem tilt (hf:∀q,q∈A→q+e∈A→(U q≤r ↔ U (q+e)≤r)):
    |U e| < |U f|:=by
  rcases le_total n m with h|h
  · exact H.smaller K he hf h
  suffices h' : |(-U e)| < |U f| by rwa[abs_neg] at h'
  rw[←map_neg]
  refine K.smaller H (e:=-e) (by rw[he,add_neg_cancel_right]) ?_ h
  intro q hq he'
  simpa using (hf _ he' (by simpa using hq)).symm
end Pillar

end Oda.Concrete.Smooth

