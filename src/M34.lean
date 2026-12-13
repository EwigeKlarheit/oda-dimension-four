import M33

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

theorem Cloud.sharp (H:Cloud X) {β:Type*} [Fintype β] (Y:β→α) (w:β→ℤ)
    (hw:∀i,0≤w i) (hx:x 0=1) (he:∑i,w i • X (Y i)=(∑i,w i) • x) :
    ∃a, ∀i, 0<w i → Y i=a:=by
  obtain ⟨n,a,ha,hs⟩:=H.barrier x hx
  refine ⟨a,?_⟩
  intro i hi
  by_contra h
  have lv(j):n (X (Y j))≤n x:=by
    by_cases eq:Y j=a
    · rw[eq];exact ha
    exact (hs _ eq).le.trans ha
  have lt:(∑j,w j*n (X (Y j)))<∑j,w j*n x:=Finset.sum_lt_sum
    (fun j _=>mul_le_mul_of_nonneg_left (lv j) (hw j))
    ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left ((hs _ h).trans_le ha) hi⟩
  have hh:=congrArg n he
  simp only [map_sum,map_zsmul] at hh
  simp only [zsmul_eq_mul,Int.cast_id,Finset.sum_mul] at hh
  exact lt.ne hh

theorem Peak.small (H:Peak X P) (x:L4)
    (hl:∀i,0≤num X P x i) (hu:∀i,num X P x i<vol X P) : x 0≠1:=by
  intro he
  have hs:=H.mass x
  rw[he,mul_one] at hs
  obtain ⟨a,ha⟩:=H.sharp P (num X P x) hl he (by rw[hs,expansion])
  have e : ∃i,0<num X P x i:=by
    by_contra! t
    have hm := Finset.sum_nonpos (s:=Finset.univ) (f:=num X P x) (fun i _=>t i)
    exact H.pos.not_ge (hs ▸ hm)
  obtain ⟨i,hi⟩:=e
  have hf:(∑ j,num X P x j)=num X P x i:=by
    refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
    intro j _ hji
    by_contra hn
    have e: P j=P i:=(ha _ ((hl j).lt_of_ne (Ne.symm hn))).trans (ha _ hi).symm
    exact hji (H.points (congrArg X e))
  exact (hu i).ne (hf.symm.trans hs)

end Oda.Concrete.White

