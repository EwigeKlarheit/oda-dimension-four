import M127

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


theorem Orders.overlap (O:Orders A U r F) (P:Orders E U s (-F)) (hx:x∈A) (he:x+e∈A)
    (ha:U x≤r) (hb:r<U (x+e)) (hd:x+e+f∈A)
    (hy:y∈E) (hu:y+f∈E) (hv:y+f+e∈E) :
    (U y≤s ↔ U (y+f)≤s) ∧ (U y≤s ↔ U (y+f+e)≤s):=by
  have hef:=O _ ⟨he,hb⟩ _ ⟨hx,ha⟩
  rw [map_add] at hef hb
  have h:=P.paired hu hv (by rw[map_add U (y+f)];linarith only [ha,hb])
    (by rw[map_add F (y+f)];linarith only [hef])
  suffices hg:U y≤s ↔ U (y+f)≤s from ⟨hg,hg.trans h⟩
  constructor
  · intro h₁;by_contra! h₂
    have hh:=P _ ⟨hv,lt_of_not_ge (mt h.mpr h₂.not_ge)⟩ _ ⟨hy,h₁⟩
    simp only [AddMonoidHom.neg_apply,map_add] at h₂ hh
    have ht:=O _ ⟨hd,show r<U (x+e+f) by simp only [map_add];linarith only [h₁,h₂,hb]⟩ _ ⟨hx,ha⟩
    simp only [map_add] at ht
    linarith only [hh,ht]
  intro h₁;by_contra! h₂
  have hh:=P _ ⟨hy,h₂⟩ _ ⟨hu,h₁⟩
  have hk:=h.mp h₁
  simp only [AddMonoidHom.neg_apply,map_add] at hk hh
  have ht:=O _ ⟨he,by rwa[map_add]⟩ _ ⟨hd,show U (x+e+f)≤r by
    simp only [map_add];linarith only [h₂,hk,ha]⟩
  simp only [map_add] at ht
  linarith only [hh,ht]

theorem Toggles.full (H:Toggles U r x (x+e)) (O:Orders A U r F) (P:Orders E U s (-F))
    (hx:x∈A) (he:x+e∈A) (hd:x+e+f∈A) (hy:y∈E) (hu:y+f∈E) (hv:y+f+e∈E):
    (U y≤s ↔ U (y+f)≤s) ∧ (U y≤s ↔ U (y+f+e)≤s):=by
  rcases H.cases' with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact O.overlap P hx he ha hb hd hy hu hv
  have hg:=O.overlap (e:=-e) (f:=f+e) P he (by simpa using hx) ha (by simpa using hb)
    (by simpa [add_comm,add_assoc,add_left_comm] using hd) hy (by rwa [←add_assoc])
    (by simpa [←add_assoc] using hu)
  simpa only [←add_assoc,add_neg_cancel_right] using hg.symm

end Oda.Concrete.Smooth

