import H20

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable (P : Pad) (B : I → Row)
theorem rim [Fintype I] (hrZZ : P.room) (hb : P.bounded B)
    (hg : P.regular B) (hp : P.broad B) :
    ∃ T : Finset I, Nonempty T ∧ P.exactSub B T ∧
      P.bounded (fun i : T => B i) ∧ P.wheel (fun i : T => B i) := by
  obtain ⟨T,ht,hf⟩ := P.minimal B
  let C : T → Row := fun i => B i
  have hb' := P.bounded_cut B hb hp ht
  obtain ⟨p,hs,hs'⟩ := hp
  have hp' : P.broad C := ⟨p,hs,fun i => hs' i⟩
  have hg' : P.regular C := by
    intro q hq i j
    exact hg q (ht q hq.1 (fun k hk => hq.2 ⟨k,hk⟩)) i j
  obtain ⟨u,hu,hu',_⟩ := hrZZ ⟨0,0⟩
  obtain ⟨i,_⟩ := hb' u hu hu'
  refine ⟨T,⟨i⟩,ht,hb',?_⟩
  intro j
  obtain ⟨_,_,_,_,r,hr,hr'⟩ := P.lean_edge C hf hp' j
  obtain ⟨x,y,k,l,hx,hy,_,hi,hi',hk,hl,hk',hl'⟩ := P.side_ends C hrZZ hb' hf hp' j
  exact P.mounted C hg' hx hy j k l hi hi' hk hl hk' hl' hr hr'

end Pad

end Oda.Concrete.Planar

