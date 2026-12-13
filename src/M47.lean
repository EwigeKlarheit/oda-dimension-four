import M46

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

namespace Peak
variable (H:Peak X P)
include H

theorem parallel {k l:Fin 4} (ek:num X P (X a) k= -vol X P)
    (el:num X P (X a) l=vol X P) (eb:num X P (X b) k=vol X P)
    (eb':num X P (X b) l=vol X P) : False:=by
  have hd:=H.pos
  have en:k≠l:=by intro e;rw[e] at ek;omega
  have hm:=num_minor en (ek ▸ (neg_ne_zero.mpr hd.ne') : num X P (X a) k≠0) b
  rw [ek,el,eb,eb',num_replace] at hm
  have hq:=H.best (Function.update (Function.update P k a) l b)
  rw [abs_le] at hq
  nlinarith only [hm,hd,hq.1]

theorem ear_values (he:num X P (X a) i=0) (hn:num X P (X a) j= -vol X P)
    {l:Fin 4} (li:l≠i) (lj:l≠j):num X P (X a) l=vol X P:=by
  have hd:=H.pos
  have hij:i≠j:=by intro e;rw[e] at he;omega
  have hj:j∈Finset.univ.erase i:=by simp[hij.symm]
  have hm:=H.mass (X a)
  rw[H.ht,mul_one] at hm
  have eq : (∑k∈(Finset.univ.erase i).erase j,num X P (X a) k)=
      (∑_k∈(Finset.univ.erase i).erase j,vol X P):=by
    rw [Finset.sum_erase_eq_sub hj,Finset.sum_erase_eq_sub (Finset.mem_univ _),
       hm,hn,he,Finset.sum_const,Finset.card_erase_of_mem hj,
       Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp;ring
  exact (Finset.sum_eq_sum_iff_of_le (fun k _=>(abs_le.mp (H.bound a k)).2)).mp eq l (by simp [li,lj])

end Peak

end Oda.Concrete.White

