Set Default Goal Selector "!".
From Stdlib Require Import List.
Import ListNotations.  
From Stdlib Require Import Arith Lia ConstructiveEpsilon.

Section Acc_to_Choice.

    Definition Delta0_choice : Type := forall (X : Type) 
    (R : X -> nat -> Prop),
    (forall x n, {R x n} + {~ R x n}) -> 
    (forall x, exists n, R x n) ->
   (forall x, {n | R x n}).


   Lemma Acc_imp_Delta0_choice : Delta0_choice.
   Proof.
    intros X R Hdec Hyp x.
    specialize (Hyp x).
    pose (R' n m := n = S m /\ not (R x m)).
    eapply constructive_indefinite_ground_description_nat_Acc ; eauto.
   Qed.
    

End Acc_to_Choice.


Section Choice_to_Acc.

  (*This formulation of Acc is such that Rocq does not derive the Acc_rect eliminator.*)
  Inductive Acc_noelim {A} (R : A -> A -> Prop) : A -> Prop :=
    Acc_intro_noelim x : (forall y : A, R y x -> Acc_noelim R y) -> Acc_noelim R x.
  
  (*We need a proof-relevant version of the usual In predicate, because we will need
   to precisely pinpoint where the element is in the list.*)
  
  Fixpoint In_type {A : Type} (a : A) (l : list A) {struct l} : Type := 
      match l with
      | [ ] => False
      | b :: l' => (b = a) + (In_type a l')
      end.
  
  Variable A : Type.
  Variable R : A -> A -> Prop.
  Variable R_lower : A -> list A.
  Variable R_lower_spec_1 : forall x y, (R y x -> In_type y (R_lower x)).
  Variable R_lower_spec_2 : forall x y, (In_type y (R_lower x) -> R y x).
  Variable R_lower_spec_inv : forall x y Hxy, R_lower_spec_2 x y (R_lower_spec_1 x y Hxy) = Hxy.

  Variable Delta0_choice : forall {X : Type} 
                                  (R : X -> nat -> Prop),
      (forall x n, {R x n} + {~ R x n}) -> 
      (forall x, exists n, R x n) ->
      (forall x, {n | R x n}).
  
  (*Again, a proof-relevant version of the Forall predicate.*)
  Inductive Forall_lower (P : A -> Type) : list A -> Type :=
  | Forall_lower_nil : Forall_lower P []
  | Forall_lower_cons {x : A} {l : list A} {p : P x} : 
    Forall_lower  P l -> Forall_lower P (x :: l).
  
  (*Commutation of Forall_lower with option.*)
  Fixpoint Forall_lower_option P l : 
    (forall x, In_type x l -> option (P x)) -> option (Forall_lower P l).
  Proof.
    refine (match l as l0 return
                  (forall x, In_type x l0 -> option (P x)) -> option (Forall_lower P l0)
            with 
            | nil => fun _ => _ 
            | a :: q => fun F => _ end).
    - econstructor ; now econstructor.
    - destruct (Forall_lower_option P q (fun x Hx => F x (inr Hx))) as [Hq | ] ; [ | exact None].
      refine (match (F a (inl eq_refl)) as p0 return (_ = p0) -> _ with 
              | None => fun _ => None 
              | Some p => _ end eq_refl).
      intros Heq.
      econstructor ; econstructor ; [assumption | eassumption].
  Defined.

    Lemma Forall_lower_option_None P l F : 
    Forall_lower_option P l F = None -> 
    {x : A & {Hx : In_type x l & (F x Hx = None)}}.
    Proof.
      induction l ; cbn.
      1: intros Heq ; now inversion Heq.
      remember (Forall_lower_option P l (fun x Hx => F x (inr Hx))) as op ; destruct op as [op | ].
      2:{ specialize (IHl _ (eq_sym Heqop)) as [x [Hx Hx']]; intros _.
          now firstorder. }
      remember (F a (inl eq_refl)) as p ; destruct p as [p | ] ; intros Heq.
      1: now inversion Heq.
      exists a ; exists (inl eq_refl).
      now firstorder.
    Qed.


    Fixpoint Forall_lower_total P l :
      Forall_lower P l -> forall x, In_type x l -> P x.
    Proof.
      intros Hyp.
      refine (match Hyp as Hyp0 in Forall_lower _ l0 
              return forall x, In_type x l0 -> P x with 
              | Forall_lower_nil _ => _ 
              | Forall_lower_cons _ H => _ 
              end).
      - intros x Hx ; exfalso ; inversion Hx.
      - clear Hyp l.
        intros x [Hnow | Hthen].  
      + now subst.
      + exact (Forall_lower_total P l0 H x Hthen).
    Defined. 

    Lemma Forall_lower_total_option P l F p :
    Forall_lower_option P l F = Some p ->
    forall x Hx, F x Hx = Some (Forall_lower_total P l p x Hx).
    Proof.
      induction l ; cbn in * ; intros Heq.
      1: now firstorder.
      intros x [Heqx | Hx] ; subst.
      - destruct (Forall_lower_option P l (fun x Hx => F x (inr Hx))) eqn: Hyp.
        + destruct (F x _) eqn: Hyp' ; cbn in *.
          * now inversion Heq ; cbn.
          * now inversion Heq.
        + now inversion Heq.
      - destruct (Forall_lower_option P l (fun x Hx => F x (inr Hx))) eqn: Hyp.
        2: now inversion Heq.
        destruct (F a _) eqn: Hyp' ; cbn in *.
        2: now inversion Heq.
        inversion Heq ; cbn.
        change (F x (inr Hx)) with ((fun y Hy => F y (inr Hy)) x Hx).
        now eapply IHl.
    Qed.

    Lemma Forall_lower_more_defined (P : A -> Type) (l : list A)
    (F G : forall x : A, In_type x l -> option (P x))
    (Hyp : forall x Hx p, F x Hx = Some p -> G x Hx = Some p) 
    (p : Forall_lower P l) :
    Forall_lower_option P l F = Some p -> Forall_lower_option P l G = Some p.
    Proof.
      induction l as [ | a q IHq] ; cbn in * ; intros Heq.
      1: assumption.
      assert (Hq : Forall_lower P q).
      { now inversion p. }
      remember (Forall_lower_option P q (fun x Hx => F x (inr Hx))) as o.
      destruct o as [o | ] ; cbn in *.
      2: now inversion Heq.
      destruct (F a) eqn: Heq'.
      2: now inversion Heq.
      unshelve erewrite IHq ; [ .. | exact (eq_sym Heqo)].
      + erewrite Hyp ; now eauto.
      + intros x Hx p' Hp' ; cbn in *.
        erewrite Hyp ; now eauto.
    Qed. 
    
    Definition Acc_noelim_lower x (y : A) (Hy : R y x) :
    Acc_noelim R x -> Acc_noelim R y.
    Proof.
      destruct 1 ; now firstorder.
    Defined.
    
    (*We now define the main fixpoint, only partially for now, with a 
      step-index n.*)
    Fixpoint F (P : A -> Type) 
    (H : forall x : A,
          (forall y : A, R y x -> Acc_noelim R y) -> 
          (forall y : A, R y x -> P y) ->
          P x)
    (n : nat) (x : A) (Hx : Acc_noelim R x) : option (P x).
    Proof.
      refine (match n with 
      |  0 => None
      |  S k => _
      end).
      pose (help := fun y (Hy : In_type y (R_lower x)) => F P H k y (Acc_noelim_lower x y (R_lower_spec_2 _ _ Hy) Hx)).
      destruct (Forall_lower_option P (R_lower x) help) as [Hq | ].
      2: exact None.
      econstructor.
      eapply H ; intros y Hy.
      1: eapply Acc_noelim_lower ; now eauto.
      eapply Forall_lower_total ; [exact Hq | ].
      now eapply R_lower_spec_1.
    Defined.

    (*Stability when increasing the step-index.*)
    Lemma F_le (P : A -> Type) 
    (H : forall x : A,
          (forall y : A, R y x -> Acc_noelim R y) -> 
          (forall y : A, R y x -> P y) ->
          P x)
     (n m : nat) :
    n <= m -> forall (x : A) (Hx : Acc_noelim R x) (p : P x),
   F P H n x Hx = Some p -> F P H m x Hx = Some p.
    Proof.
      revert m ; induction n ; cbn in * ; intros m Hm x p Hx Heq.
      1: now inversion Heq.
      destruct m ; [now inversion Hm | ] ; cbn.
      assert (Hm' : n <= m) by (now eapply le_S_n).
      specialize (IHn m Hm').
      remember (Forall_lower_option P (R_lower x) (fun y Hy => F P H n y (Acc_noelim_lower x y (R_lower_spec_2 x y Hy) p))) as op.
      destruct op as [op | ].
      2: now inversion Heq.
      epose (test := Forall_lower_more_defined P (R_lower x) _ _ _ op (eq_sym Heqop)) ; cbn in *.
      erewrite test ; eauto.
      Unshelve.
      cbn.
      intros ; now eapply IHn.
    Qed.
      

    Fixpoint Step_number (l : list A) :
    (forall x : A, In_type x l -> nat) -> nat :=
    match l with
    | [] => fun _ => 0
    | a :: q => fun H => max (H a (inl eq_refl)) (Step_number q (fun x Hx => H x (inr Hx)))
    end. 

    Lemma Step_number_le (l : list A)
    (H : forall x : A, In_type x l -> nat) :
    forall (x : A) (Hx : In_type x l),
     H x Hx <= Step_number l H.
    Proof.
      induction l as [ | a q IHq] ; cbn in *.
      - intros ; now exfalso.
      - intros x [Heqx | Hinx] ; subst.
      + now eapply PeanoNat.Nat.le_max_l.
      + etransitivity ; [ | eapply PeanoNat.Nat.le_max_r].
        etransitivity ; [ | eapply IHq].
        now eapply le_n.
    Qed.

    (*Time to prove that F is well-defined. We prove existence of a step-index,
     then we will use Delta0-choice to extract this step-index.*)
    Fixpoint whatwewant (P : A -> Type) 
    (H : forall x : A,
          (forall y : A, R y x -> Acc_noelim R y) -> 
          (forall y : A, R y x -> P y) ->
          P x)
    (x : A) (Hx : Acc_noelim R x) {struct Hx} : exists (n : nat) (p : P x), 
    F P H n x Hx = Some p.
    Proof.
      refine (match Hx as Hx0 in Acc_noelim _ x0 return 
              exists n p, F P H n x0 Hx0 = Some p
              with
              | Acc_intro_noelim _ a HAcc => _ 
              end) ; clear x Hx.
      (*We follow the computation of F and prove that if F is well-defined on all elements
       lower than a, then F is well-defined on a.*)
      enough (Hyp : exists n : nat, forall (y : A) (Hy : In_type y (R_lower a)), 
               exists p : P y, F P H n y (HAcc y (R_lower_spec_2 _ _ Hy)) = Some p).
      - destruct Hyp as [n Hn].
        exists (S n) ; cbn.
        set (F' := fun y Hy => F P H n y _).
        remember (Forall_lower_option P (R_lower a) F')
                as op.
        destruct op as [op | ] ; [ now eexists | exfalso].
        destruct (Forall_lower_option_None P (R_lower a) F' (eq_sym Heqop))
          as [x [Hin Heq]].
        specialize (Hn x Hin) as [p Hp].
        unfold F' in Heq ; cbn in *. 
        rewrite Heq in Hp ; now inversion Hp.
      - (*The number we are looking for is Step_number (R_lower a) of something, but
         we lack that something. So let us start by defining it.*)
        assert (IH' : inhabited (forall y (Hy : In_type y (R_lower a)),
                   {n : nat | exists p : P y, F P H n y (HAcc y (R_lower_spec_2 _ _ Hy)) = Some p})).
        + enough (Hyp : (forall y : {x : A & In_type x (R_lower a)}, 
                            {n : nat | exists p : P (projT1 y), 
                                F P H n _ (HAcc _ (R_lower_spec_2 _ _ (projT2 y))) = Some p})).
          { econstructor ; intros y Hy.
            now specialize (Hyp ( existT _ y Hy)). }
          (*Interestingly we need a first application of Delta0_choice here.*)
          unshelve eapply Delta0_choice.
          2: intros [x Hx] ; cbn ; now eapply whatwewant.
          intros [x Hx] n ; cbn.
          destruct (F P H n x (HAcc x (R_lower_spec_2 a x Hx))) ;
            [left ; now eexists | right].
          intros [p Hp] ; now inversion Hp.
        + (*Now that we have IH', all we need is essentially to give it as an argument
           to Step_number. *)
          destruct IH' as [IH'] ; clear whatwewant.
          enough (Hyp : {n : nat | forall (y : A) (Hy : In_type y (R_lower a)),
                       (proj1_sig (IH' y Hy)) <= n}).
          * destruct Hyp as [n Hn].
            exists n.
            intros y Hy.
            specialize (Hn y Hy).
            destruct (IH' y Hy) as [m [p Hmp]] ; exists p ; cbn in *.
            eapply F_le ; now eauto.
          * unshelve eexists (Step_number (R_lower a) _).
            1: exact (fun y Hy => proj1_sig (IH' y Hy)).
            intros y Hy.
            change (proj1_sig (IH' y Hy)) with
              ((fun y0 Hy0 => proj1_sig (IH' y0 Hy0)) y Hy).
            now eapply Step_number_le.
    Qed.

    (*We can now define Acc_rect. *)
    Lemma Acc_rect' : forall (P : A -> Type),
          (forall x : A, (forall y : A, R y x -> Acc_noelim R y) ->
          (forall y : A, R y x -> P y) -> P x) ->
          forall [x : A], Acc_noelim R x -> P x.
    Proof.
      intros P HP x Hx.
      assert (Help := fun (x : {a : A & Acc_noelim R a}) => 
                        whatwewant P HP (projT1 x) (projT2 x)).
      unshelve eapply Delta0_choice in Help.
      1: now exists x.
      - cbn in *.
        destruct Help as [n Hn].
        destruct (F P HP n x Hx) eqn: Heq.
        1: assumption.
        exfalso ; destruct Hn as [m Hm] ; now inversion Hm.
      - intros [y Hy] n ; cbn in *.
        destruct (F P HP n y Hy) eqn: Heq.
        + left ; now eexists.
        + right ; intros [p Hp] ; now inversion Hp.
    Defined.

    (*We now show that up to function extensionality, our definition computes the right thing.*)
    Variable Funext_2 : forall A B C (f g : forall x : A, B x -> C x),
        (forall x y, f x y = g x y) -> f = g.


    Lemma Acc_rect_eq : forall P H x (Hx : forall y : A, R y x -> Acc_noelim R y),
      Acc_rect' P H (Acc_intro_noelim _ _ Hx ) =
      H x Hx (fun y Hy => Acc_rect' P H (Hx y Hy)).
    Proof.
      intros P H x Hx ; unfold Acc_rect' ; cbn.
      set (test := Delta0_choice _ _ _ _) ; destruct test as [n e] ; cbn in *.
      destruct e as [p Hp] ; subst ; rewrite Hp ; cbn.
      destruct n ; cbn in * ; [now inversion Hp | ].
      destruct (Forall_lower_option P (R_lower x)
                (fun (y : A) (Hy : In_type y (R_lower x)) =>
                  F P H n y (Hx y (R_lower_spec_2 x y Hy)))) eqn: Hyp.
      2: now inversion Hp.
      inversion Hp ; cbn in * ; clear Hp.
      change (H x (fun y Hy => Hx y Hy)) with (H x Hx).
      set (h1 := fun y Hy => Forall_lower_total _ _ _ _ _).
      set (h2 := fun y Hy => _).
      enough (h1 = h2).
      1: now rewrite H0.
      unshelve eapply (Funext_2 A (fun y => R y x) _ _ _ _).
      intros a Ha.
      unfold h2 ; cbn. 
      set (test2 := Delta0_choice _ _ _ _).
      destruct test2 as [m e] ; cbn in *.
      destruct e as [p' Hp'] ; subst ; rewrite Hp' ; cbn.
      unfold h1 ; cbn.
      clear h1 h2.
      enough (Some (Forall_lower_total P (R_lower x) f a (R_lower_spec_1 x a Ha))
           = Some p').
      { now inversion H0. }
      erewrite <- Forall_lower_total_option ; [ | eassumption] ; cbn.
      erewrite R_lower_spec_inv.
      destruct (dec_le m n) as [Hnm | Hnm].
      - exact (F_le P H _ _ Hnm a (Hx a Ha) p' Hp').
      - unshelve eapply Forall_lower_total_option in Hyp ; [ | exact (R_lower_spec_1 _ _ Ha) | ].
        erewrite R_lower_spec_inv in Hyp.
        eapply Nat.lt_nge, Nat.lt_le_incl in Hnm.
        rewrite (F_le P H _ _ Hnm a (Hx a Ha) _ Hyp) in Hp' ; inversion Hp' ; subst ; assumption.
    Qed.

End Choice_to_Acc.

Section Acc_to_Choice.
  (*In this section we do the reverse direction.*)
  
  Variable Acc_elim : forall (A : Type) (R : A -> A -> Prop) 
                      (R_lower : A -> list A),
                      (forall x y : A, R y x -> In_type y (R_lower x)) ->
                      (forall x y : A, In_type y (R_lower x) -> R y x) ->
                      forall P : A -> Type,
                      (forall x : A, (forall y : A, R y x -> P y) -> P x) ->
                      forall [x : A], Acc_noelim R x -> P x.


  Variable P : nat -> bool.

  Definition R (n m : nat) : Prop := P m = false /\ n = S m.

  Definition P_l : nat -> list nat :=
  fun n => match (P n) with 
    | false => [S n]
    | true => nil
    end.
    
  Lemma P_l_spec_1 : forall (m n : nat), R n m -> In_type n (P_l m).
  Proof.
    intros n m [Hnm Heq] ; subst.
    unfold P_l.
    rewrite Hnm.
    now constructor.
  Qed.

  Lemma P_l_spec_2 : forall (m n : nat), In_type n (P_l m) -> R n m.
  Proof.  
    intros n m Hin.
    unfold P_l in Hin ; unfold R.
    destruct (dec_eq_nat m (S n)) ; subst.
    - destruct (P n).
      + now inversion Hin.
      + split ; [trivial | reflexivity].
    - destruct (P n).
      1: now inversion Hin.
      inversion Hin ; subst.
      1: exfalso ; now eapply H.
      now firstorder.
  Qed.

  Lemma P_implies_acc' : forall n : nat, P n = true -> Acc_noelim R n.
  Proof.
    intros n Hn.
    econstructor ; intros y ; unfold R ; intros [Hy Heq] ; subst.
    rewrite Hn in Hy ; now inversion Hy.
  Qed.


  Lemma P_eventually_implies_acc' : forall (n : nat) (x : nat), P (n + x) = true -> Acc_noelim R x.
  Proof.
    induction n.
    - cbn.
      now eapply P_implies_acc'.
    - cbn.
    intros x Hx ; econstructor.
    intros y [Hy Heq].
    subst.
    specialize (IHn (S x)) ; rewrite plus_n_Sm in Hx.
    now firstorder.
  Qed.

  Lemma P_eventually_implies_acc_ex' : (exists n, P n = true) -> Acc_noelim R 0.
  Proof.
    intros [n Hn].
    eapply (P_eventually_implies_acc' n 0).
    now rewrite <- plus_n_O.
  Qed.

  Lemma acc_implies_P_eventually': Acc_noelim R 0 -> {n : nat | P n = true}.
  Proof.
    eapply (Acc_elim nat R P_l P_l_spec_1 P_l_spec_2 (fun _ => {n : nat | P n = true})).
    intros x Hx.
    destruct (P x) eqn:Hyp.
    1: now exists x.
    eapply (Hx (S x)) ; split ; trivial.
  Qed.

  Theorem Acc_implies_P : (exists n, P n = true) -> {n : nat | P n = true}.
  Proof.
    intros Hyp ; eapply acc_implies_P_eventually'.
    now apply P_eventually_implies_acc_ex'.
  Qed.
End Acc_to_Choice.

Section Acc_to_Delta.
  Variable Acc_elim : forall (A : Type) (R : A -> A -> Prop) 
                      (R_lower : A -> list A),
                      (forall x y : A, R y x -> In_type y (R_lower x)) ->
                      (forall x y : A, In_type y (R_lower x) -> R y x) ->
                      forall P : A -> Type,
                      (forall x : A, (forall y : A, R y x -> P y) -> P x) ->
                      forall [x : A], Acc_noelim R x -> P x.



  Theorem Acc_implies_Delta : Delta0_choice.
  Proof.
    intros X R Hdec Hex x.
    specialize (Hdec x) ; specialize (Hex x).
    pose (P := fun n => match (Hdec n) with | left _ => true | right _ => false end).
    enough {n : nat | P n = true}.
    - destruct H as [n HP].
      exists n.
      unfold P in HP. 
      destruct (Hdec n) ; auto.
      now inversion HP.
    - eapply Acc_implies_P  ; auto.
      destruct Hex as [n Hn] ; exists n.
      unfold P.
      destruct (Hdec n) ; now firstorder.
  Qed.

End Acc_to_Delta.

