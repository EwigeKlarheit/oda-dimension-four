import M135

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


def Pillar (A:Set L4) (U:Tone) (r:ℝ) (x f:L4) (n:ℤ):Prop:=
  0≤n ∧ (∀u:ℤ,0≤u → u≤n → x+u • f∈A) ∧ Toggles U r x (x+n • f)

namespace Pillar
variable (H:Pillar A U r x f n) (K:Pillar A U r y f m) (O:Orders A U r F) (he:y=x+e)
include H K O he

theorem shorter (hf:U e*F e≤0) (hn:n≤m):
    |U e| < |U f|:=by
  obtain ⟨a,ha,hb,hu⟩:=H.2.2.split H.1
  refine hu.slide O hf (H.2.1 a ha hb.le) ?_ ?_ ?_
  · simpa only [add_smul,one_smul,←add_assoc] using H.2.1 (a+1) (by omega) (by omega)
  · rw [add_right_comm,←he];exact K.2.1 _ ha (by omega)
  rw [add_right_comm,add_right_comm x _ e,←he]
  simpa only [add_smul,one_smul,←add_assoc] using K.2.1 (a+1) (by omega) (by omega)

theorem compare (hf:U e*F e≤0):
    |U e| < |U f|:=by
  rcases le_total n m with h|h
  · exact H.shorter K O he hf h
  simpa using K.shorter H O (e:=-e) (by rw[he,add_neg_cancel_right])
    (by rw[map_neg,map_neg,neg_mul_neg];exact hf) h

end Pillar

end Oda.Concrete.Smooth

