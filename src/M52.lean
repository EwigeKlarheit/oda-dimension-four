import M51

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

def lift (S:Smooth V I) (j h k:I) (x:L4) : L4 :=
  ![1,S.sl j x,S.sl h x,S.sl k x]

def project (S:Smooth V I) (v:V) (j h k:I) (p:L4→+ℤ) : L4→+ℤ where
  toFun y:=p v*y 0-S.speed v p j*y 1-S.speed v p h*y 2-S.speed v p k*y 3
  map_zero':=by simp
  map_add' x y:=by simp only [Pi.add_apply];ring

theorem Board.project (M:S.Board v i j h k) (p:L4→+ℤ) (hx:S.sl i x=0) :
    S.project v j h k p (S.lift j h k x)=p x:=by
  change p v*1-S.speed v p j*S.sl j x-S.speed v p h*S.sl h x-S.speed v p k*S.sl k x = p x
  have :=M.loss p x
  rw[hx] at this;linarith only [this]

theorem Board.access (M:S.Board v i j h k) (hy:y 0=1) :
    ∃x,S.sl i x=0 ∧ S.lift j h k x=y:=by
  obtain ⟨x,hx,hj,hh,hk⟩:=M.site 0 (y 1) (y 2) (y 3)
  refine ⟨x,hx,?_⟩
  ext t;fin_cases t
  · exact hy.symm
  · exact hj
  · exact hh
  exact hk

theorem Team.cloud [Fintype α] (A:S.Team z i B N T X) (h₀:Fintype.card α=8)
    (M:S.Board v i j h k) : White.Cloud (fun a=>S.lift j h k (X a)):=by
  refine ⟨fun _=>rfl,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=M.access hy
    obtain ⟨a,ha⟩:=A.bars x hx
    refine ⟨S.project v j h k (N a),a,?_,?_⟩
    · rw[M.project _ (A.hit a).fit.1,M.project _ hx,(A.hit a).eq];exact ha
    intro b hb
    rw[M.project _ (A.hit b).fit.1,M.project _ (A.hit a).fit.1,(A.hit a).eq]
    exact (A.hit b).fit.2 a hb.symm
  intro y hy
  obtain ⟨x,_,rfl⟩:=M.access hy
  obtain ⟨a,e⟩:=A.codes h₀ M x
  simp only [shade,Walls.mark,Prod.mk.injEq,decide_eq_decide] at e
  refine ⟨a,?_⟩
  have aux (l:I) (hp:S.sl l (X a)%2=0 ↔ S.sl l x%2=0) :
      S.sl l (X a)≡S.sl l x [ZMOD 2]:=by unfold Int.ModEq;omega
  intro t;fin_cases t
  · exact Int.ModEq.refl _
  · exact aux _ e.1
  · exact aux _ e.2.1
  exact aux _ e.2.2

end Oda.Concrete.Smooth

