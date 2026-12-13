import M17

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

namespace Team
variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R
theorem turn_row [DecidableEq α] (H:S.Legal z i (B a) n (n (X a))) :
    S.Team z i B (Function.update N a n) (Function.update T a (n (X a))) X:=by
  refine ⟨A.toSeal.replace H (fun _=>A.transit R H),?_⟩
  intro b
  by_cases hb:b=a
  · subst b;exact (A.hit a).fit.replace n
  refine ⟨⟨(A.hit b).fit.1,?_⟩,by simpa [hb] using (A.hit b).eq⟩
  intro l hl
  by_cases e:l=a
  · subst l;simpa using A.expose R H hb
  simpa [e] using (A.hit b).fit.2 _ hl

theorem turn_many [DecidableEq α] {Y:α→L4 →+ ℤ} (H:∀a,S.Legal z i (B a) (Y a) (Y a (X a)))
    (G:Finset α): S.Team z i B (fun a=>if a∈G then Y a else N a)
      (fun a=>if a∈G then Y a (X a) else T a) X :=by
  induction G using Finset.induction_on with
  | empty => simpa using A
  | @insert a G ha ih =>
    have A':=ih.turn_row R (H a)
    convert A' using 1
    · funext b;by_cases h:b=a
      · subst b;simp
      simp [h]
    funext b;by_cases h:b=a
    · subst b;simp
    simp [h]

theorem rotate {Y:α→L4 →+ ℤ} (H:∀a,S.Legal z i (B a) (Y a) (Y a (X a))) :
    S.Team z i B Y (fun a=>Y a (X a)) X:=by
  classical
  simpa using A.turn_many R H Finset.univ

end Team

end Oda.Concrete.Smooth

