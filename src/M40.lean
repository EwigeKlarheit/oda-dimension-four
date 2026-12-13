import M39

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

def Pair (X:α→L4) (P:Fin 4→α) (i j:Fin 4) :=
  ∀x:L4,vol X P ∣ num X P x i + num X P x j

theorem Peak.white (H:Peak X P) : ∃j:Fin 4,j≠3 ∧ Pair X P j 3:=by
  by_cases h:Raw X P
  · exact ⟨0,by decide,fun x=>dvd_add (h x _) (h x _)⟩
  obtain ⟨u,t,d,F⟩:=H.scale h 3
  obtain ⟨j,hj,p⟩:=F.partner
  refine ⟨j,hj,?_⟩
  intro x
  obtain ⟨k,hk⟩:=F.dv x 3
  have eq: vol X P ∣ num X P (x-k • u) 3 := by
    rw[map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hk,F.hu,mul_comm,sub_self]
    exact dvd_zero _
  have he:=dvd_add (H.same_zero eq j) eq
  rw [map_sub,map_smul,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul] at he
  convert dvd_add he (dvd_mul_of_dvd_right p k) using 1
  ring

theorem Peak.unit_masses (H:Peak X P) (u:L4) (h d:ℤ) (F:Scale X P i u h d) :
    ∑ j,res X P u j=2*vol X P ∧ res X P u i=h ∧
    ∀j,h≤res X P u j ∧ res X P u j≤vol X P-h:=by
  have hd:=F.big
  have h' : h<vol X P :=by rw[F.hd];nlinarith only [F.hp,hd]
  have e:res X P u i=h:=by rw[res,F.hu,Int.emod_eq_of_lt F.hp.le h']
  obtain ⟨hm,hf⟩:= H.half (i:=i) (x:=u) (by rw[e];exact F.hp.ne')
  refine ⟨hm,e,?_⟩
  intro j
  have hv:h∣vol X P :=⟨d,F.hd⟩
  have hr:h∣res X P u j:=by rw[res,Int.emod_def];exact dvd_sub (F.dv u j) (dvd_mul_of_dvd_left hv _)
  have hl:=Int.le_of_dvd ((H.lo _ _).lt_of_ne (hf j).symm) hr
  have hu:=Int.le_of_dvd (sub_pos.mpr (H.hi u j)) (dvd_sub hv hr)
  exact ⟨hl,by omega⟩

end Oda.Concrete.White

