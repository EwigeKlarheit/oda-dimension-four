import M215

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
variable {F G:Tone} {x₀ x₁ y₀ y₁:L4} {r s' k' ρ:ℝ}
namespace Lane
variable (L:S.Lane z i B P Q ξ p q a b c d u w)
include L
variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R

theorem impossible (tx:ξ=false):False:=by
  subst ξ
  obtain ⟨F,hf,K,M,J⟩:=L.board.turn A R L.hp L.hq L.direct.ne
  obtain ⟨x₀,x₁,y₀,y₁,C,e⟩:=L.board.join_step R K M hf (asTone u)
  rcases L.choose_dir J with g|g
  · exact L.stopped A R J K M hf C e g
  have h:=L.transfer A R J C e
  exact L.reflect.stopped A R (Glint.flip J L.board.row) M
    (by rw[Bool.not_not,neg_neg];exact K) hf.rev C.flip (by rw[add_comm];exact h) g
end Lane

theorem Wedge.impossible [Fintype α] (L:S.Wedge z i B P Q p q a b c d)
    (A:S.Team z i B N T X) (R:S.Outside z i) :False:=by
  obtain ⟨u,w,H⟩:=L.lane A R
  exact H.impossible A R rfl

theorem Stack.impossible [Fintype α] (L:Stack B P Q false)
    (A:S.Team z i B N T X) (R:S.Outside z i) :False:=by
  obtain ⟨_,_,_,_,_,_,_,_,W⟩:=L.wedge A R
  exact W.impossible A R

theorem Eight.even [Fintype α] (A:S.Eight z i B N T X) (R:S.Outside z i):Balanced B X ∧
    ∀n t,∀P:Pane X n t,∀Q:Pane X (-n) (-(t+1)),Q.e≠P.e ∨ Q.f≠P.f:=by
  rcases A.arrangement R with H|⟨n,t,D,P,Q,e,f⟩
  · exact H
  have L:Stack B P Q false:=⟨D,rfl,rfl,e,f⟩
  exact False.elim (L.impossible A.toTeam R)

end Oda.Concrete.Smooth

