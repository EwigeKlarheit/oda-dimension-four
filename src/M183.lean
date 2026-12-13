import M182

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


def Dovetail (A E:Set L4) (U:Tone) (r s:ℝ):Prop:=
  ∃x y e,x∈A ∧ x+e∈A ∧ y∈E ∧ y+e∈E ∧ Toggles U r x (x+e) ∧ Toggles U s y (y+e)

theorem quiet_overlap (N:¬Dovetail A E U r s) (hx:x∈A) (he:x+e∈A)
    (ha:U x≤r) (hb:r<U (x+e)) (hd:x+e+f∈A)
    (hy:y∈E) (hu:y+f∈E) (hv:y+f+e∈E) :
    (U y≤s ↔ U (y+f)≤s) ∧ (U y≤s ↔ U (y+f+e)≤s):=by
  have h:U (y+f)≤s ↔ U (y+f+e)≤s:=by
    by_contra hn
    exact N ⟨x,y+f,e,hx,he,hu,hv,fun h=>hb.not_ge (h.mp ha),hn⟩
  suffices hg:U y≤s ↔ U (y+f)≤s from ⟨hg,hg.trans h⟩
  constructor
  · intro h₁;by_contra! h₂
    refine N ⟨x,y,e+f,hx,by rwa[←add_assoc],hy,by rw[add_comm e,←add_assoc];exact hv,
      fun h=>?_,fun g=>?_⟩
    · have hk:=h.mp ha
      simp only [map_add] at hb hk h₂;linarith
    have hk:=g.mp h₁;rw[add_comm e,←add_assoc] at hk
    exact h₂.not_ge (h.mpr hk)
  intro h₁;by_contra! h₂
  refine N ⟨x+e,y,f,he,hd,hy,hu,fun u=>?_,fun g=>h₂.not_ge (g.mpr h₁)⟩
  have hk:=h.mp h₁
  exact hb.not_ge (u.mpr (by simp only [map_add] at hk ⊢;linarith))

theorem Toggles.full_quiet (H:Toggles U r x (x+e)) (N:¬Dovetail A E U r s)
    (hx:x∈A) (he:x+e∈A) (hd:x+e+f∈A) (hy:y∈E) (hu:y+f∈E) (hv:y+f+e∈E):
    (U y≤s ↔ U (y+f)≤s) ∧ (U y≤s ↔ U (y+f+e)≤s):=by
  rcases H.cases' with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact quiet_overlap N hx he ha hb hd hy hu hv
  have hg:=quiet_overlap (e:=-e) (f:=f+e) N he (by simpa using hx) ha (by simpa using hb)
    (by simpa [add_comm,add_assoc,add_left_comm] using hd) hy (by rwa [←add_assoc])
    (by simpa [←add_assoc] using hu)
  simpa only [←add_assoc,add_neg_cancel_right] using hg.symm

end Oda.Concrete.Smooth

