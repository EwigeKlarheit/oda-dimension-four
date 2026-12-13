import M112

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


omit [Fintype I] in
theorem finite_plank (S:Smooth V I) (i j:I) (t a:ℤ):(S.plank i j t a).Finite:=
  (S.finite_deck i t).subset (S.plank_deck i j t a)

namespace Backed
variable {D:Swing (S.plank i j t 0) U r F b} (M:Backed D v h k)
include M

omit [Fintype I] in
theorem orient (q:L4) (hh:∀x,x=q ∨ x=q+S.step v k → x∈A):
    ∃p,p∈A ∧ p+D.step∈A:=by
  rcases M.moves with he|he
  · exact ⟨q,hh _ (.inl rfl),hh _ (.inr (by rw[he]))⟩
  exact ⟨q+S.step v k,hh _ (.inr rfl),hh _ (.inl (by rw[he,add_neg_cancel_right]))⟩

theorem rail (J:∀l,Swing (S.plank i j m 0) U s F' l)
    (P:Orders (S.plank i j m 0) U s (-F))
    (H:S.Pos i j h k m 0 0 0) (K:S.Pos i j h k m 0 0 1):
    ∃p,RailEnd J D p:=by
  obtain ⟨x,hx,hi,hj,hh,hk⟩:=H
  obtain ⟨y,hy,hi',hj',hh',hk'⟩:=K
  have he:=M.rotate.rotate.tandem (hi'.trans hi.symm) (hj'.trans hj.symm) (hh'.trans hh.symm)
  rw[hk',hk,sub_zero,one_smul] at he
  obtain ⟨p,hp,hq⟩:=M.orient (A:={p|Summit (S.plank i j m 0) (directed b D.forward) p}) x (by
    rintro _ (rfl|rfl)
    · exact M.stand M.tie ⟨hx,hi,hj⟩ hh
    rw [←he];exact M.stand M.tie ⟨hy,hi',hj'⟩ hh')
  exact ⟨p,RailEnd.of_high J D (S.finite_plank i j m 0) P hp hq.1⟩

end Backed

end Oda.Concrete.Smooth

