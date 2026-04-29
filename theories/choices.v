Require Import Arith Lia Cantor Eqdep_dec Vector.
Import Vector.VectorNotations.
Require SB.
Local Notation vec := Vector.t.

(* We define a tactic ensuring that a context is propositional *)
Ltac checkprop := 
  match goal with
  | |- ?P => let sort := type of P in
             unify sort Prop 
  end.

(* and a tactic ensuring that a context is not propositional *)
Ltac checklarge := 
  match goal with
  | |- ?P => let sort := type of P in
           unify sort Type
  end.

Tactic Notation "old_rewrite" uconstr(H) := rewrite H.
Tactic Notation "old_rewrite" uconstr(H) "in" "*" := rewrite H in *.
Tactic Notation "old_rewrite" uconstr(H) "in" ident(a) := rewrite H in a.

Tactic Notation "large_subst" := checklarge; subst.
Tactic Notation "subst" := checkprop; subst.

Tactic Notation "large_rewrite" uconstr(H) := checklarge; rewrite H.
Tactic Notation "large_rewrite" "<-" uconstr(H) := checklarge; rewrite <- H.

Tactic Notation "rewrite" uconstr(H) := checkprop; old_rewrite H.
Tactic Notation "rewrite" uconstr(H) "in" "*" := checkprop; old_rewrite H in *.
Tactic Notation "rewrite" uconstr(H) "in" ident(a) := checkprop; old_rewrite H in a.
Tactic Notation "rewrite" "<-" uconstr(H) := checkprop; rewrite <- H.

Set Default Goal Selector "!".

Notation "'Σ' x .. y , p" := (sig (fun x => .. (sig (fun y => p)) ..))
                                    (at level 200, x binder, right associativity,
                                      format "'[' 'Σ'  '/  ' x  ..  y ,  '/  ' p ']'")
    : type_scope.

Notation π1 := proj1_sig.

(* 2: Preliminaries *)

Tactic Notation "especialize" uconstr(P) := unshelve epose proof P.

Tactic Notation "especialize" uconstr(P) "as" simple_intropattern(H) := unshelve epose proof P as H.

Definition PE := forall P1 P2 : Prop, P1 <-> P2 -> P1 = P2.
Definition hprop P := forall h1 h2 : P, h1 = h2.
Definition PI := forall P : Prop, hprop P.

Lemma PE_PI_aux : (forall P : Prop, P -> P = True) -> PI.
Proof.
  intros H P h1 h2.
  apply H in h1 as e; subst.
  now destruct h1, h2.
Qed.

Lemma PE_PI : PE -> PI.
Proof.
  intros pe. apply PE_PI_aux.
  intros. apply pe.
  tauto.
Qed.

Definition CE := forall X, forall P Q : X -> Prop, (forall x, P x <-> Q x) -> P = Q.

Definition FE := 
  forall X Y (f g : X -> Y), (forall x, f x = g x) -> f = g.

Lemma PE_FE_CE : PE -> FE -> CE.
Proof.
  intros pe fe X p1 p2 H.
  apply fe. intros x. apply pe, H.
Qed.

Lemma CE_PE : CE -> PE.
Proof.
  intros ce P1 P2 H.
  especialize (ce unit (fun _ => P1) (fun _ => P2) _) as E.
  - cbn. auto.
  - apply (f_equal (fun F => F tt) E).
Qed.

Definition LEM := forall P, P \/ ~ P.

Definition ELEM := forall (A : Type), forall a b : A, a = b \/ ~ (a = b).

Lemma ELEM_LEM : (forall P : Prop, P -> P = True) -> ELEM -> LEM.
Proof.
  intros pe elem P.
  destruct (elem Prop P True) as [-> | H].
  - auto.
  - right. intros h.
    apply H, pe, h.
Qed.

Notation AC_on X Y := (forall (R : X -> Y -> Prop), (forall x, exists y, R x y) -> exists f : X -> Y, forall x, R x (f x)).

Notation AC := (forall X Y, AC_on X Y).

Definition ACΣ_on X Y := forall (R : X -> Y -> Prop), (forall x, Σ y, R x y) -> Σ f : X -> Y, forall x, R x (f x).

Definition ACΣ := forall X Y, ACΣ_on X Y.

Lemma ACΣ_holds : ACΣ.
Proof.
  intros X Y R h.
  exists (fun x => π1 (h x)).
  intros x. now destruct h.
Qed.

Definition injective {X Y} (f : X -> Y) := (forall x x', f x = f x' -> x = x').
Definition surjective {X Y} (f : X -> Y) := forall y, exists x, f x = y.

Definition sIF := forall X Y, forall g : X -> Y, surjective g -> exists f : Y -> X, forall x, g (f x) = x.

Lemma AC_sIF: AC <-> sIF.
Proof.
  split.
  - intros ac X Y g Hg.
    apply ac in Hg.
    exact Hg.
  - intros sif X Y R Htot.
    unshelve edestruct (sif { '(x, y) | R x y} X) as [f Hf].
    + intros [[x y]]. exact x.
    + intros x. destruct (Htot x) as [y Hy].
      unshelve eexists. 1: now exists (x, y).
      reflexivity.
    + cbn in *.
      unshelve eexists.
      { cbn; intros x; destruct (f x) as [ [? y] ].
        exact y. }
      cbn. intros x.
      specialize (Hf x).  destruct (f x) as [ [x' y] ].
      subst. assumption.
Qed.

Definition epi {X Y} (f : X -> Y) := forall Z (g1 g2 : Y -> Z), (forall x, g1 (f x) = g2 (f x)) -> (forall y, g1 y = g2 y).

Lemma surjective_epi {X Y} (f : X -> Y) : PE ->
  surjective f <-> epi f.
Proof.
  intros pe.
  split.
  - clear pe. intros H Z g1 g2 H12 y.
    destruct (H y) as [x <-].
    apply H12.
  - intros H y.
    specialize (H Prop (fun y => exists x, f x = y) (fun _ => True)). cbn in H.
    rewrite H. 1: econstructor.
    intros x. apply pe. firstorder eauto.
Qed.

Definition embedding {X Y} (f : X -> Y) :=
  forall y, hprop { x | f x = y}.

Definition epi' {X Y} (f : X -> Y) :=
  forall Z (f' : X -> Z),
    hprop {g | forall x : X, f' x = g (f x)}.

Definition epi'' {X Y} (f : X -> Y) :=
  forall Z, embedding (fun (g : Y -> Z) (a : X) => g (f a)). 

Definition mere (P : Type) := forall h1 h2 : P, h1 = h2.

Lemma epi_epi' {X Y} (f : X -> Y) : FE -> PI ->
  epi f <-> epi' f.
Proof.
  intros funext pi. split.
  - intros h Z g [g1 H1] [g2 H2].
    subst. cbn in *.
    unshelve epose proof (h _ g1 g2 _).
    1: firstorder congruence.
    apply funext in H. subst.
    f_equal. apply pi.
  - intros h Z g1 g2 Heq.
    enough (g1 = g2) by now subst.
    red in h.
    unshelve epose proof (h _ (fun x => (g1 (f x))) _ _).
    + exists g1. reflexivity.
    + exists g2. assumption.
    + now inversion H. 
Qed.

Lemma hprop_sigma_iff {X} P Q : PI ->
  (forall x, P x <-> Q x) -> hprop {x : X | P x} <-> hprop {x | Q x}.
Proof.
  intros pi Heq.
  split; intros h [? H1] [? H2].
  all: apply Heq in H1 as H1'.
  all: apply Heq in H2 as H2'.
  all:specialize (h (exist _ _ H1') (exist _ _ H2')).
  all:inversion h; subst.
  all:f_equal. all:apply pi.
Qed.

Lemma epi'_epi'' {X Y} (f : X -> Y) : PI -> FE ->
  epi' f <-> epi'' f.
Proof.
  intros pi funext.
  split.
  - intros h. unfold epi'', embedding.
    checkprop; setoid_rewrite <- hprop_sigma_iff; auto.
    1: apply h.
    cbn. intros. split.
    + intros. apply funext. auto.
    + intros. subst. reflexivity.
  - intros h. unfold epi'.
    checkprop; setoid_rewrite <- hprop_sigma_iff; auto.
    1: apply h.
    cbn. intros. split.
    + intros; subst. reflexivity.
    + intros. apply funext. auto.
Qed.

Lemma injective_mono {X Y} (f : X -> Y) :
  injective f <-> forall Z (g1 g2 : Z -> X), (forall z, f (g1 z) = f (g2 z)) -> (forall z, g1 z = g2 z).
Proof.
  split.
  - intros H Z g1 g2 H12 y.
    apply H, H12.
  - intros H x1 x2 H12.
    apply (H X (fun x => x1) (fun x => x2)). 
    1: auto. assumption.
Qed.

Definition Inj X Y := exists f : X -> Y, injective f.
Definition Surj X Y := exists f : X -> Y, surjective f. 

Definition PP := forall X Y, Surj X Y -> Inj Y X.

Lemma sIF_PP : sIF -> PP.
Proof.
  intros sif X Y [f Hf].
  apply sif in Hf as [g Hg].
  exists g. intros y y' H.
  rewrite <- (Hg y). rewrite <- (Hg y'). now rewrite H.
Qed.

Notation Desc :=
  (inhabited (forall X, forall P : X -> Prop, (exists x, P x) -> Σ x, P x)).

Lemma Desc_AC :
  Desc -> AC.
Proof.
  intros [D] X Y R Htot.
  unshelve eexists.
  + intros x. destruct (D _ (R x) (Htot x)) as [y Hy].
    exact y.
  + cbn. intros x. destruct D. assumption.
Qed.

Lemma AC_Desc :
  AC -> Desc.
Proof.
  intros ac.
  unshelve epose proof (ac { X & { R : X -> Prop | exists x, R x }} {X & X})
    (fun '(existT _ Y _) '(existT _ Y' _) => { e : Y = Y' | (_ : Prop)}) as [F HF].
  { destruct s as [R HR]. large_subst. exact (R y). }
  + intros. destruct x as (X & R & x & Hx).
    unshelve eexists.
    { exists X. exact x. }
    cbn. exists eq_refl. cbv. apply Hx.
  + cbn in *.
    econstructor. intros X P H.
    unshelve epose proof (HF _).
    { exists X, P. assumption. }
    cbn in *. destruct F as [a b].
    destruct H0. large_subst.
    cbn in *. exists b. assumption.
Qed.

Notation depAC_on X Y := (forall (R : forall x : X, Y x -> Prop), (forall x, exists y, R x y) -> exists f : (forall x, Y x), forall x, R x (f x)).
Notation depAC := (forall X Y, depAC_on X Y).

Lemma depAC_AC :
  depAC -> AC.
Proof.
  intros ac. intros ? ? ? ?. apply ac. assumption.
Qed.

Lemma AC_depAC :
  AC -> depAC.
Proof.
  intros ac X Y R Htot.
  apply AC_Desc in ac as [D].
  unshelve eexists.
  - intros x. destruct (D (Y x) (R x) (Htot x)) as [y Hy].
    exact y.
  - cbn. intros x. destruct D. assumption.
Qed.

Definition AC_op_on X Y := (forall (R : X -> Y -> Prop), (forall x, exists y, R x y) -> Σ f : X -> Y, forall x, R x (f x)).
Definition AC_op := inhabited (forall X Y, AC_op_on X Y).

Lemma AC_op_AC :
  AC_op -> AC.
Proof.
  intros [ac] X Y R Htot.
  apply ac in Htot as [f Hf].
  exists f. assumption.
Qed.

Lemma AC_AC_op :
  AC -> AC_op.
Proof.
  intros ac.
  unshelve epose proof (ac { '(X,Y) & { R : X -> Y -> Prop | forall x, exists y, R x y }} {'(X,Y) & X -> Y} (fun '(existT _ Y R) '(existT _ Y' f) => { e : Y = Y' & (_ : Prop)})) as [F HF].
  { destruct Y'. large_subst. exact (forall x, proj1_sig R x (f x)). }
  - intros ([X Y] & R & HR). cbn. destruct (ac X Y R) as [f Hf]; trivial.
    unshelve eexists. { exists (X,Y). exact f. }
    cbn. exists eq_refl. cbn. assumption.
  - constructor. intros X Y R HR.
    unshelve eexists.
    { specialize (HF (existT _ (X, Y) (exist _ R HR))).
      cbn in HF.
      destruct (F (existT _ (X, Y) (exist _ R HR))).
      destruct HF. large_subst. cbn in *.
      assumption.
    }
    generalize (HF (existT _ (X,Y) (exist _ R HR))).
    clear HF.
    intros H.
    destruct (F (existT _ (X, Y) (exist _ R HR))).
    cbn. destruct H.
    subst. cbn in *.
    assumption.
Qed.

Definition ACinhab_on (A : Type) (B : A -> Type) := (forall x : A, inhabited (B x)) -> inhabited (forall x : A, B x).
Definition ACinhab := forall A (B : A -> Type), ACinhab_on A B.

Lemma AC_ACinhab : AC -> ACinhab.
Proof.
  intros ac A B f.
  specialize (ac A {x : A & B x} (fun x p => projT1 p = x)).
  destruct ac as [g Hg].
  { intros; destruct (f x) as [y]; exists (existT _ x y); reflexivity. }
  constructor; intros x; specialize (Hg x).
  destruct (g x). large_rewrite <- Hg; assumption.
Qed.

Lemma ACinhab_AC : ACinhab -> AC.
Proof.
  intros ac A B R HR.
  specialize (ac A (fun x => {y | R x y})).
  destruct ac as [g].
  { intros x; destruct (HR x) as [y Hy]; constructor; now exists y. }
  exists (fun x => proj1_sig (g x)).
  intros; now destruct (g x).
Qed.

Definition OAC_on X Y := forall (R : X -> Y -> Prop), exists f : X -> Y, (forall x, exists y, R x y) -> forall x, R x (f x).

Definition IP_on A := forall (P:A -> Prop) (Q:Prop), (Q -> exists x, P x) -> exists x, Q -> P x.

Lemma OAC_impl_AC_IP A B (x : A) :
  OAC_on A B -> AC_on A B /\ IP_on B.
Proof.
  intros H. split.
  - intros R HR. destruct (H R) as [f Hf]. exists f. apply Hf, HR.
  - intros P Q H1. destruct (H (fun _ y => P y)) as [f Hf].
    exists (f x). intros HQ. apply Hf. intros _. apply H1, HQ.
Qed.

Lemma IP_AC_impl_OAC A B :
  AC_on A B -> IP_on B -> OAC_on A B.
Proof.
  intros H1 H2 R. destruct (H1 (fun x y => (exists y, R x y) -> R x y)) as [f Hf].
  - intros x. apply H2. easy.
  - exists f. intros H. intros x. apply (Hf x (H x)).
Qed.

Lemma IP_LEM :
  (forall X, X -> IP_on X) -> LEM.
Proof.
  intros H p. specialize (H (sum unit p) (inl tt)).
  pose (P (x : sum unit p) := if x then False else True).
  destruct (H P (exists x, P x)) as [[|Hp] Hx]; trivial.
  - cbn in *. right. intros Hp. apply Hx. exists (inr Hp). exact I.
  - now left.
Qed.

Definition OAC := forall X Y, inhabited X -> inhabited Y -> OAC_on X Y.

Notation COP := (inhabited (forall X, X + (X -> False))).

Lemma COP_OAC : COP -> OAC.
Proof.
  intros [ac] X Y [x0] [y0] R.
  unshelve eexists.
  + intros x. destruct (ac {y | R x y}) as [ [y] | H].
    * exact y.
    * exact y0.
  + intros Htot x. cbn. destruct ac as [ [y] | H]; eauto.
    destruct (Htot x); firstorder.
Qed.

Lemma OAC_LEM : OAC -> LEM.
Proof.
  intros oac. apply IP_LEM.
  intros. eapply OAC_impl_AC_IP. 2: eauto. assumption.
Qed.

Lemma OAC_COP : OAC -> COP.
Proof.
  intros ac.
  assert (lem : LEM) by now apply OAC_LEM.
  unshelve epose proof (ac Type {X & X + (X -> False)} _ _ (fun X '(existT _ Y _) => X = Y)) as [f Hf].
  - econstructor. exact unit.
  - econstructor. exists unit. left. econstructor.
  - econstructor. intros X.
    especialize (Hf _).
    { clear - lem. intros X. destruct (lem (inhabited X)) as [ [] | ].
      + unshelve eexists.
        * exists X. auto.
        * cbn. reflexivity.
      + unshelve eexists.
        * exists X. auto.
        * cbn. reflexivity.
    }
    specialize (H X).
    destruct (f X) as [Y [ | ]].
    + left. now large_subst.
    + right. intros. subst. auto.
Qed.

Lemma impl_cut_left (B C : Prop) : B -> (B -> C) -> B /\ C.
Proof.
  tauto.
Qed.

Lemma impl_cut_right (B C : Prop) : B -> (B -> C) -> C /\ B.
Proof.
  tauto.
Qed.

Lemma OAC_iff :
  OAC <-> AC /\ LEM.
Proof.
  split.
  - intros H. apply impl_cut_right.
    + apply IP_LEM.
      intros X x0. eapply OAC_impl_AC_IP. 1: exact x0.
      apply H. all: firstorder.
    + intros lem X Y R Htot.
      destruct (lem (inhabited X)) as [[x0] | Hi].
      2:{ unshelve eexists.
          - intros x. exfalso. firstorder.
          - intros x. cbn. destruct Hi; firstorder.
      }
      destruct (Htot x0) as [y0 _].
      eapply OAC_impl_AC_IP. 1: exact x0.
      1: apply H; firstorder.
      firstorder.
  - intros [ac lem] X Y [x0] R.
    apply IP_AC_impl_OAC. 1: apply ac.
    intros P Q.
    destruct (lem Q); firstorder.
Qed.

Lemma AC_bool_or :
  (forall X, AC_on X bool) <-> inhabited (forall P Q, P \/ Q -> P + Q).
Proof.
  split.
  - intros ac. destruct (ac ({'(P,Q) | P \/ Q})%type (fun '(exist _ (P,Q) _) b => if b then P else Q)) as [f Hf].
    + intros [[P Q] [H | H]]. 1: now exists true. now exists false.
    + econstructor. intros P Q H.
      specialize (Hf (exist _ (P, Q) H)). cbn in Hf.
      destruct f; auto.
  - intros [ac] X R Htot.
    unshelve eexists.
    + intros x. destruct (ac (R x true) (R x false)).
      * destruct (Htot x) as [[]]; eauto.
      * exact true.
      * exact false.
    + intros x; cbn. destruct ac; assumption.
Qed.

Notation DC_on X :=
  (forall R : X -> X -> Prop, (forall x, exists y, R x y) ->
                    exists f, forall i, R (f i) (f (1 + i))).
Notation DC := (forall X, inhabited X -> DC_on X).

Lemma AC_DC :
  AC -> DC.
Proof.
  intros ac X [x0] R [f Hf] % ac.
  exists (fix g n := match n with 0 => x0 | S n => f (g n) end).
  induction i; cbn; apply Hf.
Qed.

Goal forall X (P : Prop), AC_on X P.
Proof.
  intros X P R Htot.
  unshelve eexists.
  - intros x. destruct (Htot x). exact x0.
  - intros x. cbn.  destruct Htot. assumption.
Qed.

Lemma bool_elem :
  forall b1 b2 : bool, b1 = b2 \/ b1 <> b2.
Proof.
  intros [] []; firstorder congruence.
Qed.

Definition AUC_on X Y := forall R : X -> Y -> Prop, (forall x, exists! y, R x y) -> exists f : X -> Y, forall x, R x (f x).

Section Diaconescu_reverse.

  Variable A : Type.

  Variable a b : A.

  Variable thatsit : forall x : A, x = a \/ x = b.

  Lemma Inj_to_LEM :
    Inj A bool -> a = b \/ a <> b.
  Proof.
    intros [i Hi].
    destruct (bool_elem (i a) (i b)).
    + apply Hi in H.
      left. 
      auto.
    + right.
      intros hP. apply H.
      f_equal. apply hP.
  Qed.

  Variable ac : AUC_on A bool.

  Inductive rel : A -> bool -> Prop :=
  | rel1 : rel a true
  | rel2 : rel b false.

  Lemma LEM_to_Inj :
    a = b \/ a <> b -> Inj A bool.
  Proof.
    intros [].
    + exists (fun _ => true).
      subst. intros ? ?.
      destruct (thatsit x), (thatsit x');
        congruence.
    + destruct (ac rel) as [f Hf].
      * intros x.
        destruct (thatsit x); subst.
        1: exists true. 2: exists false.
        all: split; eauto using rel.
        all: inversion 1; subst; congruence.
      * exists f. intros p1 p2 He.
        pose proof (Hf p1) as H1. 
        pose proof (Hf p2) as H2. 
        destruct (f p1), (f p2); inversion H1; inversion H2; congruence.
  Qed.

End Diaconescu_reverse.

Section suspension.

  Variable suspP : Type.

  Variable surj : Surj bool suspP.

  Lemma Inj_to_LEM' :
    Inj suspP bool -> mere suspP \/ ~ mere suspP.
  Proof.
    destruct surj as [s Hs].
    intros [i Hi].
    destruct (bool_elem (i (s true)) (i (s false))).
    + apply Hi in H.
      left. 
      intros p1 p2.
      destruct (Hs p1) as [? <-], (Hs p2) as [? <-].
      destruct x, x0; auto.
    + right.
      intros hP. apply H.
      f_equal. apply hP.
  Qed.

  Variable ac : AUC_on suspP bool.

  Lemma LEM_to_Inj' :
    mere suspP \/ ~ mere suspP -> Inj suspP bool.
  Proof.
    intros [].
    + exists (fun _ => true).
      firstorder.
    + destruct surj as [s Hs].
      destruct (ac (fun x b =>
                      if b then x = s true else x = s false)) as [f Hf].
      * intros x. destruct (Hs x) as [b Hb].
        exists b. cbn. split. 1: destruct b; auto.
        intros []; subst.
        all: destruct b; auto.
        all: intros h.
        all: exfalso.
        all: apply H.
        all: intros p1 p2.
        all: destruct (Hs p1), (Hs p2); subst.
        all: destruct x, x0; auto.
      * exists f. intros p1 p2 He.
        pose proof (Hf p1).
        pose proof (Hf p2).
        destruct (f p1), (f p2); congruence.
  Qed.

End suspension.

Lemma PP_ELEM_abstract :
  PP ->
  (forall P : Prop, forall h1 h2 : P, h1 = h2) ->
  ELEM.
Proof.
  intros pp pi A a b.
  pose (S := {x | x = a \/ x = b}).
  assert (Surj bool S) as Hsurj.
  {  unshelve eexists.
     { intros [].
       1: exists a; now left.
                 1: exists b; now right.
     }
     intros [x [? | ?]]; subst.
     + exists true. reflexivity.
     + exists false. reflexivity.
  }
  assert (mere S <-> a = b).
  { split.
    + intros mS.
      pose proof (mS (exist _ a (or_introl eq_refl)) (exist _ b (or_intror eq_refl))).
      inversion H. reflexivity.
    + intros ->.
      intros [] [].
      destruct o, o0; subst.
      all: try reflexivity.
      all: now rewrite (pi _ (or_introl eq_refl) (or_intror eq_refl)).
  }
  rewrite <- H.
  apply Inj_to_LEM'.
  2: apply pp.
  all: assumption.
Qed.

Lemma PP_ELEM_direct :
  PP ->
  (forall P : Prop, forall h1 h2 : P, ~~ h1 = h2) ->
  ELEM.
Proof.
  intros pp pi A a b.
  pose (S x := x = a \/ x = b).
  assert (forall h : {x | S x}, exists e, (e = true /\ proj1_sig h = a) \/ (e = false /\ proj1_sig h = b)).
  {
    intros [x [ | ]]; subst; cbn; eauto.
  }
  red in pp.
  edestruct (pp bool {x : A | S x}) as [f hf].
  - unshelve eexists.
    { intros [].
      1: exists a; now left.
      1: exists b; now right.
    }
    intros [x [|]]; subst.
    + exists true. reflexivity.
    + exists false. reflexivity.
  - specialize (hf ltac:(exists a; red; auto) ltac:(exists b; red; auto)) as hf.
    cbn in *.
    destruct (bool_elem (f (exist (fun x : A => S x) a (or_introl eq_refl))) (f (exist (fun x : A => S x) b (or_intror eq_refl)))).
    + left. apply hf in H0.
      inversion H0. reflexivity.
    + right. intros ->. 
      specialize (pi (S _) (or_introl eq_refl) (or_intror eq_refl)).
      apply pi. clear pi. intros pi.
      apply H0. rewrite pi.
      reflexivity.
Qed.

Lemma ELEM_LEM_strong :
  ~~ (forall P : Prop, ~~ (P -> ~~ P = True)) -> ELEM -> LEM.
Proof.
  intros pe e P.
  destruct (e Prop P True).
  - subst. firstorder.
  - right. intros h.
    firstorder.
Qed.
(* By an idea Andrew Swan brought forward in the HoTT-Zulip, the assumption that every type can be equipped with an irreflexive and extensional relation implies excluded middle, provided some mild extensionality assumptions that hold in HoTT. The result translates to Coq's type theory under the sole assumption of propositional extensionality. Also, a slight strengthening is that not full extensionality of the orders is required but only the uniqueness of minimal elements. *)

Section WO.

  (* We first assume extensionality of propositions. *)

  Hypothesis PET : forall (P : Prop), P -> P = True.

  (* In Coq's type theory this implies proof irrelevance. *)

  Lemma _PI (P : Prop) (H H' : P) :
    H = H'.
  Proof.
    assert (P = True) as ->.
    - apply PET. tauto.
    - destruct H, H'. reflexivity.
  Qed.

  (* Next we assume some proposition P and define the type X of propositions Q not apart from P. *)

  Variable P : Prop.

  Definition X := { Q | ~ P <> Q }.

  (* Finally we assume a relation lt on X that is irreflexive and has at most one minimum. *)

  Variable lt : X -> X -> Prop.

  Hypothesis lt_irref : forall x, ~ lt x x.
  Hypothesis lt_minunique : forall x y, (forall z, ~ lt z x) -> (forall z, ~ lt z y) -> x = y.

  (* The first lemma shows that the elements of X are not apart. *)

  Lemma X_eq' (x y : X) :
    ~ x <> y.
  Proof.
    intros H. destruct x as [Q HQ], y as [Q' HQ'].
    apply HQ. intros H1. apply HQ'. intros H2.
    apply H. rewrite H1 in H2. destruct H2. f_equal. apply _PI.
  Qed.

  (* This implies that any element of X is minimal... *)

  Lemma X_min (y x : X) :
    ~ lt x y.
  Proof.
    intros H. apply (X_eq' x y). intros ->. now apply lt_irref in H.
  Qed.

  (* ...and therefore all elements of X are equal. *)

  Lemma X_eq (x y : X) :
    x = y.
  Proof.
    apply lt_minunique.
    all: apply X_min.
  Qed.

  (* This is enough to derive that P is stable under double negation. *)

  Lemma WO_DN :
    ~ ~ P -> P.
  Proof.
    intros HDN.
    assert (HP : ~ P <> P). { intros H. now apply H. }
    assert (HT : ~ P <> True). { intros H. apply HDN. intros H'. apply H. apply PET. tauto. }
    specialize (X_eq (exist _ P HP) (exist _ True HT)). injection 1 as H. rewrite H. tauto.
  Qed.

End WO.

Section Berardi.

(* We assume a proposition with two proofs.
   The goal is to show that both proofs are equal. *)

Inductive Bool : Prop :=
| T : Bool
| F : Bool.

(* We assume determinable equality for propositions. *)

Hypothesis DEP :
  forall (x y : Prop), x = y \/ ~ x = y.

(* Uniqueness of identity proofs follows. *)

Lemma Hedberg :
  forall (x : Prop) (H : x = x), H = eq_refl.
Proof.
  intros x H. pattern H. apply Eqdep_dec.K_dec; auto.
Qed.

(* Powerset operation *)

Definition pow (P : Prop) :=
  P -> Bool.

(* Paradoxical universe *)

Definition U :=
  forall P, pow P.

(* We want to show that pow U is a retract of U.
   The surjection U -> pow U is easily defined. *)

Definition sur : U -> pow U :=
  fun u => u U.

(* The injection pow U -> U takes a set h : pow U and a proposition P.
   To return a set in pow P as desired, a case distinction on U = P is performed.
   If U = P, then we just return the set h.
   If U <> P, we can return any set in pow P, for instance the empty set fun _ => F. *)

Definition inj : pow U -> U :=
  fun h P => match DEP U P with
        | or_introl E => eq_ind U pow h P E
        | or_intror _ => fun p => F
        end.
(* We illustrate that these functions indeed make pow U a retract of U. *)

Lemma sur_inj (h: pow U) :
  sur (inj h) = h.
Proof. 
  unfold sur, inj. destruct (DEP U U) as [|H].
  - rewrite (Hedberg _ e). reflexivity.
  - contradiction.
Qed.

(* We define the paradoxical Russell set in the usual fashion. *)

Definition Not (b : Bool) :=
  if b then F else T.

Definition R : U :=
  inj (fun u => Not (u U u)).

(* This paradoxical set yields a fixed-point of Not. *)

Lemma Not_fix :
  R _ R = Not (R _ R).
Proof.
  unfold R at 1. unfold inj.
  destruct (DEP U U) as [H|H].
  - rewrite (Hedberg _ H). reflexivity.
  - contradiction.
Qed.

(* This implies that T = F. *)

Theorem PI' :
  T = F.
Proof.
  specialize Not_fix. unfold Not.
  destruct (R _ R); now intros ->.
Qed.

(* We conclude proof irrelevance. *)

Section PI.

Variables (P : Prop) (H1 H2 : P).

Definition f_ (b : Bool) :=
  if b then H1 else H2.

Theorem Coquand :
  H1 = H2.
Proof.
  change (f_ T = f_ F). now rewrite PI'.
Qed.

End PI.

End Berardi.

Definition AUC := forall X Y, forall R : X -> Y -> Prop, (forall x, exists! y, R x y) -> exists f : X -> Y, forall x, R x (f x).

Lemma AUC_bool_or :
  (forall X, AUC_on X bool) <-> inhabited (forall P, P \/ ~ P -> P + ~ P).
Proof.
  split.
  - intros ac. destruct (ac ({P | P \/ ~P})%type (fun '(exist _ P _) b => if b then P else ~P)) as [f Hf].
    + intros [P [H | H]]. 1:{ exists true. firstorder. destruct x'; firstorder. }
      exists false; firstorder. destruct x'; firstorder.
    + econstructor. intros P H.
      specialize (Hf (exist _ P H)). cbn in Hf.
      destruct f; auto.
  - intros [ac] X R Htot.
    unshelve eexists.
    + intros x. destruct (ac (R x true)).
      * destruct (Htot x) as [[]]; firstorder congruence.
      * exact true.
      * exact false.
    + intros x; cbn. destruct ac.
      1: assumption.
      destruct (Htot x) as [ [] ]; firstorder congruence.
Qed.

Goal FE -> forall X Y, AUC_on X Y ->
            forall R : X -> Y -> Prop,
              (forall x : X, exists ! y : Y, R x y) ->
              exists! f : X -> Y, forall x : X, R x (f x).
Proof.
  intros funext X Y auc R Htot.
  specialize (auc _ Htot) as [f Hf].
  exists f. split. 1: assumption.
  intros g Hg. apply funext.
  intros x. specialize (Htot x) as (y & Hy & Hu).
  rewrite <- (Hu (f x));  auto.
Qed.

Lemma AUC_on_func_AUC_on : FE ->
  forall X Y Z, inhabited Z -> AUC_on X (Z -> Y) -> AUC_on X Y.
Proof.
  intros funext X Y Z [z0] ac R Htot.
  destruct (ac (fun n f => (forall n m, f n = f m) /\ R n (f z0))) as [C HC].
  { intros x. destruct (Htot x) as [y Hy].
    exists (fun _ => y). firstorder. apply funext.
    intros. apply H0. specialize H1 with (m := z0). rewrite H1. assumption.
  }
  exists (fun n => C n z0).
  firstorder.
Qed.

Lemma AUC_on_AUC_on_func : FE ->
  forall Y, AUC_on nat Y -> AUC_on nat (nat -> Y).
Proof.
  intros funext Y ac R Htot.
  red in ac.
  pose (R_fun xn m :=
             let '(x,n) := of_nat xn in 
             exists α, R x α /\ α n = m).
  assert (forall xn, exists! m, R_fun xn m) as HR_funtot.
  {
    subst R_fun. cbn.
    intros x.
    destruct (of_nat x) as [n m].
    destruct (Htot n) as [f Hf].
    exists (f m).
    split.
    { exists f. firstorder. }
    intros ? (g & Hg1 & Hg2).
    subst. destruct Hf as (_ & Hf).
    rewrite <- (Hf g); auto.
  }
  destruct (ac R_fun HR_funtot) as [C HC].
  exists (fun x n => C (to_nat (x, n))).
  intros x.
  destruct (Htot x) as [f0 [Hf1 Hf2]].
  subst R_fun.
  enough (f0 = (fun n : nat => C (to_nat (x, n)))) as -> by auto.
  apply funext.
  intros n.
  destruct (HR_funtot (to_nat (x,n))) as [m [Hm1 Hm2]].
  rewrite cancel_of_to in *.
  destruct Hm1 as (f1 & H1 & <-).
  assert (f0 = f1) as <- by auto.
  apply Hm2.
  exists f0. split; auto.
  cbn in HC.
  specialize (HC (to_nat (x, n))).
  rewrite cancel_of_to in *.
  apply Hm2. assumption.
Qed.

Notation Iota :=
  (inhabited (forall X, forall R : X -> Prop, (exists! y, R y) -> { x | R x})).

Definition AUC_sig :=
  inhabited (forall X Y, forall R : X -> Y -> Prop, (forall x, exists! y, R x y) -> { f | forall x, R x (f x) }).

Lemma AUC_Iota :
  AUC -> Iota.
Proof.
  intros ac.
  unshelve epose proof (ac { X & { R : X -> Prop | exists! x, R x }} {X & X})
                           (fun '(existT _ Y _) '(existT _ Y' _) => { e : Y = Y' | (_ : Prop)}) as [F HF].
  { destruct s as [R HR]. large_subst. exact (R y). }
  - intros. destruct x as (X & R & x & Hx).
    unshelve eexists.
    { exists X. exact x. }
    split.
    + exists eq_refl. cbn. apply Hx.
    + intros [X' x'] [-> H].
      cbn in *. f_equal. apply Hx. assumption.
  - cbn in *. 
    econstructor. intros X P H.
    unshelve epose proof (HF _).
    { exists X, P. exact H. }
    cbn in *. destruct F as [a b].
    destruct H0.
    large_subst. cbn in *. exists b. assumption.
Qed.

Lemma Iota_AUC :
  Iota -> AUC.
Proof.
  intros [I] X Y R H.
  unshelve eexists.
  - intros x. destruct (I Y (R x)); auto.
  - intros x. cbn. destruct I; auto.
Qed.

Lemma AUC_AUC_sig :
  AUC -> AUC_sig.
Proof.
  intros [I] % AUC_Iota.
  econstructor. intros X Y R Htot.
  unshelve econstructor.
  - intros x. destruct (I Y (R x) (Htot x)) as [y Hy].
    exact y.
  - intros x. cbn. destruct I. assumption.
Qed.

Definition RAC_on X Y :=
  forall R : X -> Y -> Prop, (forall x, exists y, R x y) ->
   exists f : X -> Y -> Prop, (forall x, exists! y, f x y) /\
                      (forall x y , f x y -> R x y).

Lemma RAC_iff X Y :
  AC_on X Y <-> RAC_on X Y /\ AUC_on X Y.
Proof.
  split. 1: intros ac; split.
  - intros R Htot. destruct (ac R Htot) as [f Hf].
    exists (fun x y => y = f x). split; firstorder try congruence.
    subst. auto.
  - intros ? ?. apply ac. firstorder.
  - intros [rac auc] R Htot.
    apply rac in Htot as (R' & H1 & H2).
    apply auc in H1 as [f Hf].
    exists f. firstorder.
Qed.

Lemma LEM_RAC : LEM -> (forall X, RAC_on X bool).
Proof.
  intros lem X R Htot.
  exists (fun x (b : bool) => if b then R x b else ~ R x true).
  split.
  - intros x.
    destruct (lem (R x true)).
    + exists true; split; auto.
      intros []; firstorder congruence.
    + exists false; split; auto.
      intros []; firstorder congruence.
  - intros ? [] H; auto.
    destruct (Htot x) as [ [] ]; firstorder congruence.
Qed.

Definition OUAC_on X Y := forall R : X -> Y -> Prop,
  exists f : X -> Y,
    (forall x : X, exists! y : Y, R x y) ->
    forall x : X, R x (f x).

Definition OUAC := forall X Y, inhabited X -> inhabited Y -> OUAC_on X Y.

Lemma OUAC_iff : 
  OUAC <-> inhabited (AUC * (forall P : Prop, P + (~ P))).
Proof.
  split. 
  - intros oauc. econstructor. apply impl_cut_right.
    + intros P. especialize (@oauc unit (sum unit (P \/ ~ P)) _ _ (fun _ x => if x then False else True)) as [f Hf].
      1: firstorder. 1: firstorder.
      destruct (f tt) eqn: He.
      * right. intros p. replace False with (if f tt then False else True) by now rewrite He.
        apply Hf. intros _. exists (inr (or_introl p)). firstorder.
        destruct x'; firstorder. f_equal. apply pi.
      * apply o.
    + intros lem X Y R Htot.
      destruct (lem (inhabited X)) as [[x0] | Hi].
      2:{ unshelve eexists.
          - intros x. exfalso. firstorder.
          - intros x. cbn. destruct Hi; firstorder.
      }
      destruct (Htot x0) as [y0 _].
      especialize (oauc X Y _ _ R) as [f Hf]. 1,2 : firstorder.
      exists f. firstorder.
  - intros [auc lem] X Y HX HY R.
    destruct (lem ((forall x : X, exists! y : Y, R x y))) as [H | H].
    + destruct (auc _ _ _ H) as [f Hf]. firstorder.
    + destruct HY as [y0].
      exists (fun _ => y0).
      firstorder.
Qed.

Lemma OUAC_iff : PI ->
  OUAC <-> AUC /\ LEM.
Proof.
  intros pi.
  split. 
  - intros oauc. apply impl_cut_right.
    + intros P. especialize (@oauc unit (sum unit (P \/ ~ P)) _ _ (fun _ x => if x then False else True)) as [f Hf].
      1: firstorder. 1: firstorder.
      destruct (f tt) eqn: He.
      * right. intros p. replace False with (if f tt then False else True) by now rewrite He.
        apply Hf. intros _. exists (inr (or_introl p)). firstorder.
        destruct x'; firstorder. f_equal. apply pi.
      * apply o.
    + intros lem X Y R Htot.
      destruct (lem (inhabited X)) as [[x0] | Hi].
      2:{ unshelve eexists.
          - intros x. exfalso. firstorder.
          - intros x. cbn. destruct Hi; firstorder.
      }
      destruct (Htot x0) as [y0 _].
      especialize (oauc X Y _ _ R) as [f Hf]. 1,2 : firstorder.
      exists f. firstorder.
  - intros [auc lem] X Y HX HY R.
    destruct (lem ((forall x : X, exists! y : Y, R x y))) as [H | H].
    + destruct (auc _ _ _ H) as [f Hf]. firstorder.
    + destruct HY as [y0].
      exists (fun _ => y0).
      firstorder.
Qed.

Definition min := forall (P : nat -> Prop),
  forall n, P n -> exists k, P k /\ ~ exists m : nat, m < k /\ P m.

Lemma LEM_min : LEM -> min.
Proof.
  intros lem P n hn.
  induction n as [n IH] using lt_wf_ind.
  destruct (lem (exists m, m < n /\ P m)) as [ (m & hm1 & hm2) | h].
  - eapply IH; eassumption.
  - exists n. split; assumption.
Qed.

Lemma LEM_AUC_CC :
  LEM /\ AUC -> AC_on nat nat.
Proof.
  intros [lem C] R Htot.
  destruct (C nat nat (fun x y => R x y /\ ~ exists y', y' < y /\ R x y')).
  - intros x. destruct (Htot x) as [y Hy].
    destruct LEM_min with (P := R x) (n := y) as [y' Hy'].
    + assumption.
    + assumption.
    + exists y'. split. 1: firstorder.
      intros y'' [H1 H2].
      assert (y' < y'' \/ y' = y'' \/ y' > y'') by lia.
      firstorder.
  - firstorder.
Qed.

(* Collapse of the arithmetical hierarchy under AUC and LPO *)

Module LPO_S2LEM. Section LPO_S2LEM.


  Variable f : nat -> nat -> bool.

  Hypothesis lpo : forall g : nat -> bool, (exists n, g n = true) + (~ exists n, g n = true).

  Definition F x :=
    if lpo (fun n => negb (f x n)) then false else true.

  Lemma LPO_S2LEM :
    (exists x, forall n, f x n = true) \/ (~ exists x, forall n, f x n = true).
  Proof.
    destruct (lpo F) as [[x Hx]|H].
    - left. exists x. unfold F in Hx. destruct lpo as [H|H]; try discriminate.
      intros n. destruct f eqn: Hn; trivial. contradict H. exists n. now rewrite Hn.
    - right. intros [x Hx]. apply H. exists x. unfold F.
      destruct lpo as [[k Hk]|H']; trivial. rewrite Hx in Hk. apply Hk.
  Qed.

End LPO_S2LEM.
End LPO_S2LEM.

Lemma AUC_dec X (P : X -> Prop) :
  (forall x, P x \/ ~ P x) -> AUC_on X bool -> inhabited (forall x, P x + ~ P x).
Proof.
  intros dec auc.
  destruct (auc (fun x b => if b then P x else ~ P x)) as [f Hf].
  - intros x. destruct (dec x) as [H|H].
    + exists true. firstorder. destruct x'; firstorder.
    + exists false. firstorder. destruct x'; firstorder.
  - constructor. intros x. specialize (Hf x). destruct f; tauto.
Qed.

Definition definite {X} (p : X -> Prop) := forall x, p x \/ ~ p x.

Definition LPO :=
  definite (fun f : nat -> bool => exists n, f n = true).

Definition S2LEM :=
  definite (fun f : nat -> nat -> bool => exists x, forall n, f x n = true).

Definition SLPO :=
  inhabited (forall f : nat -> bool, (exists n, f n = true) + (~ exists n, f n = true)).

Lemma AUC_LPO_SLPO :
  AUC_on (nat -> bool) bool -> LPO -> SLPO.
Proof.
  intros auc [lpo] % AUC_dec; trivial. now constructor.
Qed.

Lemma AUC_LPO_S2LEM :
  SLPO -> S2LEM.
Proof.
  intros [lpo]. intros f. now apply LPO_S2LEM.LPO_S2LEM.
Qed.

Set Implicit Arguments.

Inductive isΣsem : nat -> forall (k: nat), ((vec nat k) -> Prop) -> Prop :=
  | isΣsem0_ {k} p (f: vec nat k -> bool) : (forall v, p v <-> f v = true) -> isΣsem 0 p
  | isΣsemS_ {n} {k} p' {p: vec nat (S k) -> Prop} : @isΠsem n (S k) p -> (forall v, p' v <-> exists x, p (x::v)) -> @isΣsem (S n) k p' 
  with isΠsem : nat -> forall (k: nat), ((vec nat k) -> Prop) -> Prop :=
  | isΠsem0_ {k} p (f: vec nat k -> bool) : (forall v, p v <-> f v = true) -> isΠsem 0 p
  | isΠsemS_ {n} {k} p' {p: vec nat (S k) -> Prop} : @isΣsem n (S k) p -> (forall v, p' v <-> forall x, p (x::v)) -> @isΠsem (S n) k p'.

Unset Implicit Arguments.

Scheme isΣsem_isΠsem_ind := Induction for isΣsem Sort Prop
  with isΠsem_isΣsem_ind := Induction for isΠsem Sort Prop.
Combined Scheme isΣsem_isΠsem_mutind from isΣsem_isΠsem_ind, isΠsem_isΣsem_ind.

Lemma SLPO_hierarchy_collapse :
  (forall n k (p : vec nat k -> Prop), isΣsem n p -> SLPO -> exists f, forall v, p v <-> f v = true)
  /\ (forall n k (p : vec nat k -> Prop), isΠsem n p -> SLPO -> exists f, forall v, p v <-> f v = true).
Proof.
  eapply isΣsem_isΠsem_mutind; intros.
  - econstructor. eauto.
  - destruct (H H0) as [f Hf]. destruct H0 as [lpo]. 
      exists (fun v => if lpo (fun x => f (x :: v)) then true else false).
      intros v. rewrite i0. destruct lpo as [H'|H']; firstorder congruence.
  - econstructor. eauto.
  - destruct (H H0) as [f Hf]. destruct H0 as [lpo].
    exists (fun v => if lpo (fun x => negb (f (x :: v))) then false else true).
    intros v. rewrite i0. destruct lpo as [H'|H']; split; try firstorder congruence.
    + destruct H' as [x Hx]. intros H'. specialize (H' x). rewrite Hf in H'. now rewrite H' in Hx.
    + intros _ x. apply Hf. destruct f eqn: Hx; trivial. contradict H'. exists x. now rewrite Hx.
Qed.

Definition LEM_Σ n := forall k (p: vec nat k -> Prop), isΣsem n p -> definite p.  

Lemma AUC_hierarchy_collapse n :
  AUC -> LEM_Σ 1 -> LEM_Σ (S n).
Proof.
  intros auc lpo k p [f Hf] % SLPO_hierarchy_collapse.
  - intros v. rewrite Hf. destruct f; firstorder congruence.
  - apply AUC_dec. 2: firstorder. intros f. apply (lpo 0 (fun v => exists x, f x = true)).
    + constructor 2 with (fun v => f (hd v) = true).
      * constructor 1 with (fun v => f (hd v)). reflexivity.
      * reflexivity.
    + apply nil.
Qed.

Definition iIFP := forall X Y, inhabited X -> forall f : X -> Y, injective f -> exists g : Y -> X, forall x, g (f x) = x.
Definition coPP := forall X Y, inhabited X -> Inj X Y -> Surj Y X.

Lemma iIFP_coPP : iIFP -> coPP.
Proof.
  intros C X Y iX [i Hi].
  destruct (C X Y iX i Hi) as [f Hf].
  exists f. firstorder.
Qed.

Definition LEM_mere := forall P : Prop, mere P -> P \/ ~ P.

Definition coPP' := forall X Y, inhabited X -> Inj X Y ->
                           exists f : Y -> X, forall Z (g1 g2 : X -> Z), (forall x, g1 (f x) = g2 (f x)) -> (forall y, g1 y = g2 y).

Lemma Surj_omniscient_LEM B (P : Prop) : mere P ->
                              (forall p : B -> bool, (exists b, p b = true) \/ forall b, p b = false) ->
  Surj B (option P) -> P \/ ~ P.
Proof.
  intros mP H.
  intros [g Hg].
  cbn in *.
  destruct (H (fun b => if g b then true else false))
    as [ [b Hb] | Hb].
  - destruct (g b) eqn:E; try congruence.
    auto.
  - right. intros HP.
    destruct (Hg (Some HP)) as [b h].
    specialize (Hb b).
    rewrite h in Hb. congruence.
Qed.
  
Lemma Surj_bool_iff_LEM (P : Prop) : mere P ->
  Surj bool (option P) <-> P \/ ~ P.
Proof.
  intros mP.
  split.
  { intros [g Hg].
    cbn in *.
    destruct (g true) eqn:e1, (g false) eqn:e2;
      auto.
    right. intros H.
    destruct (Hg (Some H)) as [b Hb].
    destruct b; congruence.
  }
  intros [].
  - exists (fun b : bool => if b then Some H else None).
    intros [].
    + exists true. f_equal. firstorder.
    + now exists false.
  - exists (fun b => None).
    intros [].
    + tauto.
    + now exists false.
Qed.

Lemma coPP_LEM' : coPP -> LEM_mere.
Proof.
  intros C P mP.
  apply Surj_bool_iff_LEM; auto.
  apply C.
  - econstructor. exact None.
  - unshelve eexists.
    { intros []. 1: exact true. 1: exact false. }
    cbn. intros [ ? | ] [ ? | ]; try congruence.
    intros _. repeat f_equal.
    apply mP.
Qed.

Lemma coPP'_LEM : coPP' -> LEM_mere.
Proof.
  intros C P mP.
  unshelve edestruct (C (option P) bool) as [g Hg].
  - econstructor. exact None.
  - unshelve eexists.
    { intros []. 1: exact true. 1: exact false. }
    cbn. intros [ ? | ] [ ? | ]; try congruence.
    intros _. repeat f_equal.
    apply mP.
  - cbn in *.
    destruct (g true) as [ HP | ] eqn:E.
    1: auto.
    destruct (g false) as [ HP | ] eqn:Ef.
    1: auto.
    right.
    intros HP.
    unshelve epose proof (Hg bool (fun x => match x with None => false | _ => true end) (fun _ => false) _ (Some HP)).
    { intros [].
      + rewrite E.  reflexivity.
      + rewrite Ef. reflexivity.
    }
    cbn in *. 
    congruence.
Qed.

Section iIFP_AUC.

Variable A B : Type.
Variable R : A -> B -> Prop.

Variable R_mere : forall a b, mere (R a b).

Variable R_uniq : forall x, exists! y, R x y.

Lemma R_fun : forall x y y', R x y -> R x y' -> y = y'.
Proof. firstorder congruence. Qed.

Definition range :=
  { p : A * B | R (fst p) (snd p) }.

Definition i : range -> A :=
  fun p => fst (proj1_sig p).

Lemma i_inj p p' :
  i p = i p' -> p = p'.
Proof.
  destruct p as [[a b] H], p' as [[a' b'] H'].
  cbn in *. intros Hab. destruct Hab. unshelve eapply eq_exist_curried.
  - firstorder congruence. 
  - cbn. destruct R_uniq as [? u]. cbn.
    destruct u as [? e]. cbn.
    cbv. destruct e. destruct e.
    apply R_mere.
Qed.

Lemma sur_AUC (s : A -> range) :
  (forall p, s (i p) = p) -> exists f : A -> B, forall x, R x (f x).
Proof.
  intros Hs. exists (fun x => snd (proj1_sig (s x))).
  intros x. destruct (R_uniq x) as (y & Hy & Hy2).
  specialize (Hs (exist _ (x,y) Hy)). cbn in Hs.
  rewrite Hs. cbn. apply Hy.
Qed.

End iIFP_AUC.

Lemma iIFP_spec : iIFP /\ PI <-> LEM /\ AUC.
Proof.
  split.
  - intros [C pi]. eapply impl_cut_left.
    + (* iIFP implies LEM  *)
      intros P.
      eapply coPP_LEM'. 1: apply iIFP_coPP, C.
      apply pi.
    + (* iIFP implies AUX  *)
      intros lem X Y R H.
      destruct (lem (inhabited X)) as [[x0] | Hx0].
      2:{ unshelve eexists. { intros x0. destruct Hx0.
          firstorder. } intros. destruct Hx0. firstorder. }
      unshelve epose proof (C _ _ _ (@i X Y R)) as [s Hs].
      { destruct (H x0) as [y0]. econstructor. exists (x0, y0). cbn. firstorder. }
      2:{ eapply sur_AUC. 1: firstorder. eassumption. }
      red. intros. eapply i_inj. { intros. apply pi.  } (* use of PI to show mere R *)
      all: eassumption. 
  - (* LEM and AUC imply iIFP  *)
    intros [lem C].
    apply impl_cut_right.
    1:{ intros ? ? ?. unshelve eapply (Coquand _ _ h1 h2).
        intros. apply lem. }
    intros pi X Y [x0] i Hinj.
    red in C.
    unshelve epose proof (C Y X (fun y x => i x = y \/ x = x0 /\ ~ exists x, i x = y) _) as [g Hg]; cbn in *.
    { intros y. destruct (lem (exists x, i x = y)) as [ [x' H] | ].
        2: firstorder.
        exists x'. split. 1: eauto.
        intros ? [ | ]. 1: eapply Hinj; congruence.
        firstorder.
    }
    exists g. intros x.
    eapply Hinj.
    destruct (Hg (i x)) as [H | H].
    + now rewrite H.
    + destruct H as [_ []]. eauto.
Qed.

Notation hLEM := (inhabited (forall T, mere T -> T + (T -> False))).

Lemma iIFP_hLEM : LEM /\ AUC -> hLEM.
Proof.
  intros [lem [auc] % AUC_AUC_sig].
  econstructor. intros T mT.
  destruct (auc unit (T + (T -> False))%type (fun x t => True)) as [f Hf].
  - intros _.
    destruct (lem (inhabited T)) as [[t] | Ht].
    + exists (inl t). firstorder. destruct x'; try congruence.
      f_equal. apply mT.
    + unshelve eexists.
      { right. intros t. apply Ht. econstructor. auto. }
      firstorder. destruct x'.
      * exfalso. apply Ht. econstructor. assumption.
      * f_equal. apply Coquand. intros. apply lem.
  - apply f. econstructor.
Qed.

Lemma hLEM_iIFP : PI -> hLEM -> iIFP.
Proof.
  intros pi [C] X Y [x0] i Hinj.
  unshelve eexists.
  { intros y.
    destruct (C {x | i x = y}) as [ [x Hx] | Hx].
    - intros [] []; subst. apply Hinj in e0 as e.
      subst. f_equal. apply pi.
    - exact x.
    - exact x0.
  }
  intros x.
  cbn. destruct C as [ [x' Hx'] | Hx'].
  - firstorder.
  - destruct Hx'. eauto.
Qed.

Definition CB :=
  forall X Y, forall f : X -> Y, forall g : Y -> X, injective f -> injective g -> exists h1 : X -> Y, exists h2 : Y -> X, (forall x, h2 (h1 x) = x) /\ (forall y, h1 (h2 y) = y).

Notation SCB :=
  (inhabited (
      forall X Y, forall f : X -> Y, forall g : Y -> X, injective f -> injective g -> { h1 : X -> Y & {h2 : Y -> X | (forall x, h2 (h1 x) = x) /\ (forall y, h1 (h2 y) = y)}})).

Lemma LEM_AUC_SCB :
  LEM -> AUC -> SCB.
Proof.
  intros lem auc.
  apply AUC_AUC_sig in auc as [auc].
  econstructor.
  intros X Y f g Hf Hg.
  pose (R := SB.R f g).
  assert (H1 : forall x, exists! y, R x y). {
    intros x.
    destruct (SB.R_tot f g lem x) as [y Hy].
    exists y. split; try assumption.
    intros. eapply SB.R_fun; eauto.
  }
  assert (H2 : forall y, exists! x, R x y). {
    intros y.
    destruct (SB.R_sur f g lem y) as [x Hx].
    exists x. split; try assumption.
    intros. eapply SB.R_inj; eauto.
  }
  apply auc in H1 as [h1 Hh1].
  apply auc in H2 as [h2 Hh2].
  exists h1, h2. split.
  - intros x. eapply SB.R_inj.
    all: try eassumption.
    1: apply Hh2.
    eapply Hh1.
  - intros y. eapply SB.R_fun.
    all: try eassumption.
    1: eapply Hh1.
    eapply Hh2.
Qed.

Lemma SCB_CB :
  SCB -> CB.
Proof.
  intros [scb] X Y f g Hf Hg.
  destruct (scb X Y f g Hf Hg) as (h1 & h2 & H).
  exists h1, h2. apply H.
Qed.

Lemma LEM_AUC_CB :
  LEM -> AUC -> CB.
Proof.
  intros lem auc.
  apply SCB_CB, LEM_AUC_SCB; assumption.
Qed.

Lemma CB_enum : PI ->
  CB -> forall P : nat -> Prop, forall x0, P x0 -> exists f : nat -> nat,
      forall x, P x <-> exists n, x = f n.
Proof.
  intros pi cb P x0 Hx0.
  unshelve edestruct (cb nat (SB.codom P)) as (h1 & h2 & H).
  - unfold SB.codom. intros k. right.
    exists (2 * k + 1). exists k. reflexivity. 
  - intros [[n] | [n]]; exact n.
  - intros ? ? [=]. assumption.
  - intros [(? & ? & ? & ?) | (? & ? & ?)] [(? & ? & ? & ?) | (? & ? & ?)] [=]; subst.
    all: f_equal.
    + assert (x1= x3) by lia. subst.
      repeat f_equal. apply pi.
    + lia.
    + lia.
    + assert (x1 = x3) by lia. subst.
      repeat f_equal. 
  - exists (SB.h' h1 x0).
    unshelve eapply (SB.countable h1 _ x0).
    2: auto.
    intros x. exists (h2 x). firstorder.
Qed.

Lemma CB_LEM : PI -> FE ->
  CB -> LEM.
Proof.
  intros pi fe cb P. eapply SB.SBE_PXM; try assumption.
  2: apply pi.
  red. intros X Y f g Hf Hg.
  edestruct (cb _ _ _ _ Hf Hg) as (h1 & h2 & H1 & H2).
  exists h1. split.
  - red. intros. apply (f_equal h2) in H.
    now rewrite ! H1 in H.
  - red. intros y. exists (h2 y). auto.
Qed.

Lemma SCB_to : FE ->
  SCB /\ PI -> LEM /\ AUC.
Proof.
  intros fe [[scb] pi].
  apply iIFP_spec.
  split; try assumption.
  apply hLEM_iIFP; try assumption.
  econstructor. intros P hP.
  destruct (scb _ _ (SB.inj1 P) (@SB.inj2 P)) as [h1 [h2 HH]].
  + apply SB.inj_inj1.
  + now apply SB.inj_inj2.
  + edestruct (SB.X_dec); try assumption.
    { intros y. exists (h2 y). eapply HH. }
    all: auto.
Qed.

Lemma SCB_from : FE ->
  LEM /\ AUC -> SCB /\ PI.
Proof.
  intros fe [lem auc].
  split.
  - apply LEM_AUC_SCB; eauto.
  - intros P ? ?. eapply Coquand.
    intros; apply lem.
Qed.

Lemma R_uniq_dec Y (R : Y -> Prop) :
  (forall y1 y2 : Y, y1 = y2 \/ y1 <> y2) ->
  (exists! y, R y) -> (forall y, R y \/ ~ R y).
Proof.
  intros H Huniq y.
  destruct Huniq as (y0 & H1 & H2).
  destruct (H y y0) as [-> | ]; firstorder.
Qed.

Lemma R_uniq_bool_ex X Y (R : X -> Y -> Prop) :
  (forall x y, R x y \/ ~ R x y) -> 
  forall x y, exists ! b : bool, b = true <-> R x y.
Proof.
  intros Hdec x y.
  destruct (Hdec x y) as [H | H] ; [exists true | exists false].
  all: split; try now firstorder.
  destruct x' ; now firstorder.
Qed.

Definition DecAC X Y := forall R : X -> Y -> bool, (forall x, exists n, R x n = true) -> exists f : X -> Y, forall x, R x (f x) = true.

Lemma DecAC_bool X :
  DecAC X bool.
Proof.
  intros R Htot.
  exists (fun x => R x true).
  intros x.
  destruct (Htot x) as [n Hn].
  destruct n.
  1: rewrite Hn; assumption.
  destruct (R x true) eqn:E;
    assumption.
Qed.

Section minimise.

  Variable R : nat -> bool.
  
  Lemma minimise_bounded : forall k,
    { n0 | R n0 = true /\ (forall m, m < n0 -> R m = false) } + 
    { forall m, m <= k -> R m = false }.
  Proof.
    induction k.
    - destruct (R 0) eqn:R0.
      + left. exists 0. firstorder lia. 
      + right. intros. eauto with arith.
    - destruct IHk as [[n0 [Rn0 Hmin]] | H].
      + left. exists n0. eauto with arith. 
      + destruct (R (S k)) eqn:RSk.
        * left. exists (S k). eauto with arith.
        * right. intros m Hm. inversion Hm; eauto with arith.
  Qed.

End minimise.

Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).

Section AUC_Decidable_Choice.

  Lemma AUC_DecCC_allX (X : Type) (E : EqDec X) (pair : X -> X * X) (impair : X * X -> X)
  (pair_spec_1: forall x, pair (impair x) = x) :
  AUC_on X bool /\ DecAC X X -> AUC_on X X.
  Proof.
    intros * [auc dcc] R Htot.
    assert (forall x y, R x y \/ ~ R x y) as HRdec.
    { intros x. apply R_uniq_dec. 2: firstorder.
    intros y1 y2.
    destruct (E y1 y2) ; firstorder.
    }
    pose (R' := fun (xy : X) (b : bool) => let '(x,y) := pair xy in b = true <-> R x y).
    assert (forall xy, exists! b : bool, R' xy b) as Htotb.
    { intros xy ; unfold R'.
      destruct (pair xy) as [x y].
      now eapply R_uniq_bool_ex.
    }
    apply auc in Htotb as [f Hf].
    assert (H: forall x, exists y, f (impair (x, y)) = true).
    { intros x. destruct (Htot x) as (y & Hy & _).
      specialize (Hf (impair (x,y))) ; unfold R' in Hf.
      rewrite pair_spec_1 in Hf.
      firstorder.
    }
    apply dcc in H as [g Hg].
    exists g. intros x.
    specialize (Hf (impair (x,g x))) ; unfold R' in Hf.
    rewrite pair_spec_1 in Hf.
    firstorder.
Qed.

Lemma AUC_DecCC :
  AUC_on nat bool /\ DecAC nat nat <-> AUC_on nat nat.
Proof.
  split.
  { unshelve eapply AUC_DecCC_allX.
    1: exact of_nat.
    1: exact to_nat.
    1: now eapply Nat.eq_dec.
    intros x ; now rewrite cancel_of_to.
  }
  intros auc. split.
  - intros R Htot.
  unfold AUC_on in auc ; cbn in *.
  pose (R' := fun x y => y <= 1 /\ R x (if y =? 0 then true else false)).
  destruct (auc R') as [f Hf].
    + intros x. destruct (Htot x) as [y Hy].
      exists (if y then 0 else 1). destruct y; try now firstorder.
      * unfold R' ; unfold unique ; cbn.
        split ; try now firstorder.
        destruct x'; now firstorder congruence.
      * split ; try now firstorder.
       destruct x' as [ | []]; try lia; try now firstorder congruence.
       -- unfold R' ; intros [Hle HR] ; unfold unique in Hy . cbn in HR. lia.
    + exists (fun x => if f x =? 0 then true else false).
      now firstorder.
  - intros R Htot.
    unfold AUC_on in auc ; cbn in *.
    assert (forall x, exists n, R x n = true /\ forall m, (m < n) -> R x m = false) as Hmin.
    { intros x. destruct (Htot x) as [n Hn]. clear - Hn.
      destruct (minimise_bounded (R x) n) as [[n0 Hres] | Hnone].
      - exists n0. exact Hres.
      - rewrite Hnone in Hn. 2: lia. congruence.
    }
    assert (forall x, exists! n, R x n = true /\ forall m, (m < n) -> R x m = false) as Hminu.
    { intros x. destruct (Hmin x) as (n & H1 & H2).
      exists n. firstorder. assert ((n < x') \/ n = x' \/ (x' < n)) by lia.
      firstorder congruence.
    }
    apply auc in Hminu.
    firstorder.
Qed.

End AUC_Decidable_Choice.

Section Sigma.

Definition Delta0_choice : Type := forall {X Y : Type}
    (R : X -> Y -> Prop),
    (forall x n, {R x n} + {~ R x n}) -> 
    (forall x, exists n, R x n) ->
   (forall x, {n | R x n}).

Definition Sigma {X : Type} (R : X -> X -> Prop) :=
      { R' : X -> X -> X -> bool |
        forall (x y : X), R x y <-> (exists n, R' x y n = true)}.

Lemma Choice_Sigma {X : Type}(pair : X -> X * X) 
  (impair : X * X -> X)
  (pair_spec_1: forall x, pair (impair x) = x) :
  Delta0_choice ->
  forall R : X -> X -> Prop, Sigma R ->
                   (forall x, exists n, R x n) ->
                   forall x, {n | R x n}.
Proof.
  intros D R HSig HR ; unfold Delta0_choice in D.
  specialize (D X).
  unfold Sigma in HSig.
  destruct HSig as [R' HR'].
  pose (R'' := fun x n => let '(y,z):= pair n in R' x y z = true).
  assert (forall x, exists n, R'' x n).
  { unfold R''. intros x.
    destruct (HR x) as [n Hn].
    apply HR' in Hn ; destruct Hn as [m Hm].
    exists (impair (n, m)).
    now rewrite pair_spec_1.
  }
  intros n.
  unshelve eapply D in H ; [exact n | | ].
  - destruct H as [m Hm].
    unfold R'' in Hm.
    destruct (pair m) as [m1 m2].
    exists m1.
    eapply HR' ; now exists m2.
  - unfold R'' ; intros k m.
    destruct (pair m).
    destruct (R' k x x0) ; now firstorder.
Qed.

End Sigma.
