import M41

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

theorem triple (f:Fin 4→ℤ) {D h:ℤ} (hm:∑ k,f k=2*D)
    (hu:∀k,f k≤D-h) (he:f i=h) (hij:i≠j) {l:Fin 4} (hil:i≠l) (hjl:j≠l) :
    D-f j≤f l:=by
  let s := ((Finset.univ.erase i).erase j).erase l
  have ht : l∈(Finset.univ.erase i).erase j:=by simp [Ne.symm hil,Ne.symm hjl]
  have hp : j∈Finset.univ.erase i:=by simp [Ne.symm hij]
  have hn : s.card=1:=by
    rw [show s=((Finset.univ.erase i).erase j).erase l from rfl,Finset.card_erase_of_mem ht,
      Finset.card_erase_of_mem hp, Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide
  have hh : (∑k∈s,f k)≤(∑ _k∈s,(D-h)):=Finset.sum_le_sum fun k _=>hu k
  rw [Finset.sum_const,hn,one_smul] at hh
  dsimp only [s] at hh
  rw[Finset.sum_erase_eq_sub ht, Finset.sum_erase_eq_sub hp,
    Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hh
  omega

end Oda.Concrete.White

