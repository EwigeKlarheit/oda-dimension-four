import P61

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Ridge38
variable {A : Set L4} {F G : Tone} {y : L4} {m n : ℤ}

variable {e r s : L4}

/-- Two transitions, one hitting the integer from below and the other
from above, must charge the same primitive row. Its determinant bound
excludes the jump, including for the first nonsmooth section. -/
theorem no_turns (ht : t=0 ∨ t=1) (U : S.Triad i H e r s P Q)
    (M : Pit (S.deck i t) H P Q w)
    (D : Turn (S.deck i t) H P Q w F) (E : Turn (S.deck i t) H P Q w G)
    (hx : x∈S.deck i t) (mx : F x=F w) (px : P x<P w)
    (hy : y∈S.deck i t) (my : G y=G w) (py : P w<P y) : False := by
  obtain ⟨v,j,h,k,L⟩ := shore M D ht
  obtain ⟨eq,g,a,b,c,d,u,y',T⟩ := L.drop M D ht U
  subst eq
  obtain ⟨v',l,h',k',L'⟩ := shore M E ht
  have hl := T.unique L'.2.1 (fun _ hx hy=>L'.charge M E ht U hx hy)
  subst l
  have xj := (L.1.flats ht (x:=x) ⟨hx,fun z hz=>(D.2.1.2 z hz).trans_eq mx.symm⟩).1
  have yj := (L'.1.flats ht (x:=y) ⟨hy,fun z hz=>(E.2.1.2 z hz).trans_eq my.symm⟩).1
  exact T.no_jump M D L U hx xj px hy yj py

end Ridge38

end Oda.Concrete.Smooth
