import M284
import P175

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {m:L4→+ℤ} {s:ℤ} {P:Pane X n t} {Q:Pane X m s}
variable {p q u w:L4→+ℤ} {r l k a b:ℤ}

variable {c d:ℤ}

variable {ξ:Bool}

theorem Eight.no_checkered [Fintype α] (A:S.Eight z i B N T X)
    (R:S.Outside z i) (D:Double X n t) (P:Pane X n t) (H:P.Checkered B):False:=by
  obtain ⟨Q⟩:=A.toTeam.pane (A.toTeam.card R) D.flip
  refine A.toTeam.no_diag_distinct R D P Q H.1 H.2.1 H.2.2 ?_
  intro u hu w hw
  obtain ⟨P',hP,eP⟩:∃P':Pane X n t,P'.Checkered B ∧ P'.e=u:=by
    rcases hu with h|h
    · exact ⟨P,H,h.symm⟩
    exact ⟨P.swap,H.swapped,h.symm⟩
  obtain ⟨Q',eQ⟩:∃Q':Pane X (-n) (-(t+1)),Q'.e=w:=by
    rcases hw with h|h
    · exact ⟨Q,h.symm⟩
    exact ⟨Q.swap,h.symm⟩
  have ex (L:Pane X (-n) (-(t+1))) (e:L.e=P'.e):False:=
    A.no_diag_shared R D P' L hP.1 hP.2.1 hP.2.2 e (fun {_ _ _ _ _ _ _}=>A.no_curb R)
  exact ⟨fun h=>ex Q' (by rw[eP,eQ,h]),fun h=>ex Q'.stepB (by rw[eP,Q'.step_e,eQ,h])⟩

theorem Eight.impossible [Fintype α] (A:S.Eight z i B N T X) (R:S.Outside z i):False:=by
  obtain ⟨n,t,D,⟨P⟩,⟨Q⟩⟩:=A.toTeam.howe_full (A.toTeam.card R)
  have h:=(A.even R).1
  obtain ⟨P',hP⟩:=(P.binary D h false).resolve_left (A.no_checkered R D P)
  obtain ⟨Q',hQ⟩:=(Q.binary D.flip h true).resolve_left (A.no_checkered R D.flip Q)
  exact A.no_curb R (P:=P') (Q:=Q') (ξ:=false) ⟨D,rfl,rfl,hP,hQ⟩

end Oda.Concrete.Smooth

