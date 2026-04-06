From Stdlib Require Import Classes.RelationClasses.
From Stdlib Require Morphisms Program.Basics.

(* remove when https://github.com/coq/coq/pull/19673 is merged *)
Set Warnings "-notation-incompatible-prefix".
From Staged Require Export HeapF.
Set Warnings "notation-incompatible-prefix".
From Staged Require Export LibFmap.
From Staged Require Export ExtraTactics.

Local Open Scope string_scope.
(* Local Open Scope nat_scope. *)
Local Open Scope Z_scope.
Local Open Scope list_scope.

Set Implicit Arguments.

(** * Programs *)
Definition var : Type := string.
Definition var_eq := String.string_dec.

Definition loc := nat.

(** Runtime representation of types, for match and type testing/casts.
  Very lossy - for example, list only checks that the topmost constructor is nil
  or cons, and arrows cannot talk about the arity, or types of arguments and
  return value. *)
Inductive tag :=
  | tag_int
  | tag_bool
  | tag_str
  | tag_arrow (* maybe add arity *)
  | tag_nil
  | tag_cons
  | tag_list.

Inductive val :=
  | vunit : val
  | vint : Z -> val
  | vfun : var -> expr -> val
  | vfix : var -> var -> expr -> val
  | vloc : loc -> val
  | vstr : string -> val
  | vbool : bool -> val
  | vconstr0 : string -> val
  | vconstr1 : string -> val -> val
  | vconstr2 : string -> val -> val -> val
  (* | vhandle : nat -> val *) (* commented out: replaced by ppar *)
  | verr : val
  | vabort : val

with expr : Type :=
  | pvar (x: var)
  | pval (v: val)
  | plet (x: var) (e1 e2: expr)
  | pif (b: expr) (e1: expr) (e2: expr)
  | pmatch (e: expr) (cases: list (tag * expr))
  | papp (x: expr) (a: expr)
  | pfun (x: var) (e: expr)
  | pfix (f: var) (x: var) (e: expr)
  | pfst (t: expr)
  | psnd (t: expr)
  | pminus (x y: expr)
  | padd (x y: expr)
  | ptypetest (tag: tag) (e: expr)
  | passert (b: expr)
  | pref (v: expr)
  | pderef (v: expr)
  | passign (x: expr) (v: expr)
  (* | pfork (e: expr) *) (* commented out: replaced by ppar *)
  (* | pjoin (e: expr) *) (* commented out: replaced by ppar *)
  | ppar (e1: expr) (e2: expr)   (* parallel composition: runs e1 and e2 concurrently *)
  (* internal: produced by NA1 steps, consumed by NA2 steps *)
  | pderef_na2 (p: loc)
  | passign_na2 (p: loc) (v: val)
  .

Implicit Types e: expr.
Implicit Types r v: val.

#[global]
Instance Inhab_val : Inhab val.
Proof.
  constructor.
  exists vunit.
  constructor.
Qed.

(* Fixpoint val_dec (x y : val) : { x = y } + { x <> y }
with expr_dec (x y : expr) : { x = y } + { x <> y }.
Proof.
  hint Z.eq_dec, var_eq, Nat.eq_dec, Bool.bool_dec.
  hint string_dec.
  intros. decide equality; jauto. apply expr_dec.
Qed.
Defined. *)

Fixpoint subst (y:var) (w:val) (e:expr) : expr :=
  let aux t := subst y w t in
  let sub_case c := match c with | (tag, eb) => (tag, aux eb) end in
  let if_y_eq x t1 t2 := if var_eq x y then t1 else t2 in
  match e with
  | pval v => pval v
  | padd e1 e2 => padd (aux e1) (aux e2)
  | pminus e1 e2 => pminus (aux e1) (aux e2)
  | pfst e => pfst (aux e)
  | psnd e => psnd (aux e)
  | pvar x => if_y_eq x (pval w) e
  | passert e => passert (aux e)
  | pderef e => pderef (aux e)
  | passign e1 e2 => passign (aux e1) (aux e2)
  | pref e => pref (aux e)
  | pfun x t1 => pfun x (if_y_eq x t1 (aux t1))
  | pfix f x t1 => pfix f x (if_y_eq f t1 (if_y_eq x t1 (aux t1)))
  | papp e1 e2 => papp (aux e1) (aux e2)
  | ptypetest tag e => ptypetest tag (aux e)
  | plet x t1 t2 => plet x (aux t1) (if_y_eq x t2 (aux t2))
  | pif t0 t1 t2 => pif (aux t0) (aux t1) (aux t2)
  | pmatch e cases => pmatch (aux e) (List.map sub_case cases)
  (* | pfork e => pfork (aux e) *) (* commented out: replaced by ppar *)
  (* | pjoin e => pjoin (aux e) *) (* commented out: replaced by ppar *)
  | ppar e1 e2 => ppar (aux e1) (aux e2)
  | pderef_na2 p => pderef_na2 p
  | passign_na2 p v => passign_na2 p v
  end.

Definition vcons a b : val := vconstr2 "cons" a b.
Definition vnil : val := vconstr0 "nil".
Definition vpair (v1 v2 : val) : val := vconstr2 "pair" v1 v2.

Definition interpret_tag tag v : bool :=
  match tag, v with
  | tag_int, vint _ => true
  | tag_bool, vbool _ => true
  | tag_str, vstr _ => true
  | tag_nil, vconstr0 "nil" => true
  | tag_cons, vconstr2 "cons" _ _ => true
  (* match is aware of subtyping at runtime *)
  | tag_list, vconstr0 "nil" => true
  | tag_list, vconstr2 "cons" _ _ => true
  | _, _ => false
  end.

(* [(Integer) i] *)
Definition ptypecast tag (v:val) :=
  plet "_ok" (ptypetest tag (pval v))
    (pif (pvar "_ok") (pval v) (pval vabort)).

Definition pletcast x tag e1 e2 : expr :=
  (plet x e1
    (plet "_xb" (ptypetest tag (pvar x))
      (pif (pvar "_xb") e2 (pval vabort)))).

Inductive lock_state :=
  | lst_read (n : nat)
  | lst_write.

Definition cell := (val * lock_state)%type.

#[global]
Instance Inhab_cell : Inhab cell.
Proof. constructor. exists (vunit, lst_read 0). constructor. Qed.

Module Cell.
  Definition value := cell.
End Cell.

Module Export Heap := HeapF.HeapSetup Cell.

Definition empty_heap : heap := Fmap.empty.

Implicit Types h: heap.

Inductive bigstep : heap -> expr -> heap -> val -> Prop :=
  | eval_pval : forall h v,
    bigstep h (pval v) h v

  (* there is no var rule *)

  | eval_plet : forall h1 h3 h2 x e1 e2 v Re,
    bigstep h1 e1 h3 v -> v <> vabort ->
    bigstep h3 (subst x v e2) h2 Re ->
    bigstep h1 (plet x e1 e2) h2 Re

  | eval_plet_abort : forall h1 h2 x e1 e2 v,
    bigstep h1 e1 h2 v -> v = vabort ->
    (* bigstep h2 (pval v) h2 v -> *)
    bigstep h1 (plet x e1 e2) h2 v

  | eval_padd : forall h x y,
    bigstep h (padd (pval (vint x)) (pval (vint y))) h (vint (x + y))

  | eval_pminus : forall h x y,
    bigstep h (pminus (pval (vint x)) (pval (vint y))) h (vint (x - y))

  | eval_pfst1 : forall x h v,
    bigstep h (pfst (pval (vconstr1 x v))) h v

  | eval_pfst2 : forall x h v1 v2,
    bigstep h (pfst (pval (vconstr2 x v1 v2))) h v1

  | eval_psnd2 : forall x h v1 v2,
    bigstep h (psnd (pval (vconstr2 x v1 v2))) h v2

  | eval_pfun : forall h x e,
    bigstep h (pfun x e) h (vfun x e)

  | eval_pfix : forall h x e xf,
    bigstep h (pfix xf x e) h (vfix xf x e)

  | eval_app_fun : forall v1 v2 h x e Re,
    v1 = vfun x e ->
    bigstep h (subst x v2 e) h Re ->
    bigstep h (papp (pval v1) (pval v2)) h Re

  | eval_app_fix : forall v1 v2 h x e Re xf,
    v1 = vfix xf x e ->
    bigstep h (subst x v2 (subst xf v1 e)) h Re ->
    bigstep h (papp (pval v1) (pval v2)) h Re

  | eval_pif_true : forall h1 h2 Re e1 e2,
    bigstep h1 e1 h2 Re ->
    bigstep h1 (pif (pval (vbool true)) e1 e2) h2 Re

  | eval_pif_false : forall h1 h2 Re e1 e2,
    bigstep h1 e2 h2 Re ->
    bigstep h1 (pif (pval (vbool false)) e1 e2) h2 Re

  | eval_pref : forall h v p,
    ~ Fmap.indom h p ->
    bigstep h (pref (pval v)) (Fmap.update h p (v, lst_read 0)) (vloc p)

  | eval_pderef : forall h p v ls,
    Fmap.indom h p ->
    Fmap.read h p = (v, ls) ->
    ls = lst_read 0 ->
    bigstep h (pderef (pval (vloc p))) h v

  | eval_passign : forall h p v old_v old_ls,
    Fmap.indom h p ->
    Fmap.read h p = (old_v, old_ls) ->
    old_ls = lst_read 0 ->
    bigstep h (passign (pval (vloc p)) (pval v)) (Fmap.update h p (v, lst_read 0)) vunit

  | eval_passert : forall h,
    bigstep h (passert (pval (vbool true))) h vunit

  | eval_ptypetest : forall h tag v,
    bigstep h (ptypetest tag (pval v)) h (vbool (interpret_tag tag v))

  (* the meaning of an empty match is undefined.
    it is ensured externally that matches are always non-empty,
    by completing them with an abort case. *)

  | eval_pmatch : forall h1 h2 v tag eb cs r,
    interpret_tag tag v = true ->
    bigstep h1 eb h2 r ->
    bigstep h1 (pmatch (pval v) ((tag, eb)::cs)) h2 r

  | eval_pmatch_skip : forall h1 h2 v tag eb cs r,
    interpret_tag tag v = false ->
    bigstep h1 (pmatch (pval v) cs) h2 r ->
    bigstep h1 (pmatch (pval v) ((tag, eb)::cs)) h2 r

  .

Example e1_let: exists h,
  bigstep empty_heap
    (plet "x" (pval (vbool false))
      (pvar "x")) h (vbool false).
Proof.
  exists empty_heap.
  applys eval_plet.
  - applys eval_pval.
  - unfold not. intros. discriminate.
  - simpl.
    applys eval_pval.
Qed.

Example e1: exists h v,
  bigstep empty_heap (pref (pval (vint 2))) h v.
Proof.
  exists (Fmap.single (1%nat) (vint 2, lst_read 0)).
  exists (vloc (1%nat)).
  applys_eq eval_pref.
  - unfold Fmap.update.
    fmap_eq.
    reflexivity.
  - applys fmap_indom_empty.
Qed.

Inductive bigstep_pure : expr -> val -> Prop :=
  | pure_pval : forall v,
    bigstep_pure (pval v) v

  (* there is no var rule *)

  | pure_plet : forall x e1 e2 v Re,
    bigstep_pure e1 v -> v <> vabort ->
    bigstep_pure (subst x v e2) Re ->
    bigstep_pure (plet x e1 e2) Re

  (* | pure_plet_abort : forall x e1 e2 v,
    bigstep_pure e1 v -> v = vabort ->
    (* bigstep_pure h2 (pval v) h2 v -> *)
    bigstep_pure (plet x e1 e2) v *)

  | pure_padd : forall x y,
    bigstep_pure (padd (pval (vint x)) (pval (vint y))) (vint (x + y))

  | pure_pminus : forall x y,
    bigstep_pure (pminus (pval (vint x)) (pval (vint y))) (vint (x - y))

  | pure_pfst1 : forall x v,
    bigstep_pure (pfst (pval (vconstr1 x v))) v

  | pure_pfst2 : forall x v1 v2,
    bigstep_pure (pfst (pval (vconstr2 x v1 v2))) v1

  | pure_psnd2 : forall x v1 v2,
    bigstep_pure (psnd (pval (vconstr2 x v1 v2))) v2

  | pure_pfun : forall x e,
    bigstep_pure (pfun x e) (vfun x e)

  | pure_pfix : forall x e xf,
    bigstep_pure (pfix xf x e) (vfix xf x e)

  | pure_app_fun : forall v1 v2 x e Re,
    v1 = vfun x e ->
    bigstep_pure (subst x v2 e) Re ->
    bigstep_pure (papp (pval v1) (pval v2)) Re

  | pure_app_fix : forall v1 v2 x e Re xf,
    v1 = vfix xf x e ->
    bigstep_pure (subst x v2 (subst xf v1 e)) Re ->
    bigstep_pure (papp (pval v1) (pval v2)) Re

  | pure_pif_true : forall Re e1 e2,
    bigstep_pure e1 Re ->
    bigstep_pure (pif (pval (vbool true)) e1 e2) Re

  | pure_pif_false : forall Re e1 e2,
    bigstep_pure e2 Re ->
    bigstep_pure (pif (pval (vbool false)) e1 e2) Re

  | pure_passert :
    bigstep_pure (passert (pval (vbool true))) vunit

  | pure_ptypetest : forall tag v,
    bigstep_pure (ptypetest tag (pval v)) (vbool (interpret_tag tag v))

  (* the meaning of an empty match is undefined.
    it is ensured externally that matches are always non-empty,
    by completing them with an abort case. *)

  | pure_pmatch : forall v tag eb cs r,
    interpret_tag tag v = true ->
    bigstep_pure eb r ->
    bigstep_pure (pmatch (pval v) ((tag, eb)::cs)) r

  | pure_pmatch_skip : forall v tag eb cs r,
    interpret_tag tag v = false ->
    bigstep_pure (pmatch (pval v) cs) r ->
    bigstep_pure (pmatch (pval v) ((tag, eb)::cs)) r

  .


(** * Small-step semantics *)
(* Each heap operation is split into two steps (NA1 and NA2) to make
   intermediate lock states visible for data race detection. *)

(** Head reductions: the "leaf" computation steps with no context. *)
Inductive head_step : heap -> expr -> heap -> expr -> Prop :=

  (* === Heap operations === *)

  (* Allocation: single step, fresh location gets lst_read 0 *)
  | head_step_ref : forall h v p,
    ~ Fmap.indom h p ->
    head_step h (pref (pval v)) (Fmap.update h p (v, lst_read 0)) (pval (vloc p))

  (* Deref NA1: acquire read lock (r_n -> r_{n+1}) *)
  | head_step_deref_na1 : forall h p v n,
    Fmap.indom h p ->
    Fmap.read h p = (v, lst_read n) ->
    head_step h (pderef (pval (vloc p))) (Fmap.update h p (v, lst_read (S n))) (pderef_na2 p)

  (* Deref NA2: release read lock and return value (r_{n+1} -> r_n) *)
  | head_step_deref_na2 : forall h p v n,
    Fmap.indom h p ->
    Fmap.read h p = (v, lst_read (S n)) ->
    head_step h (pderef_na2 p) (Fmap.update h p (v, lst_read n)) (pval v)

  (* Assign NA1: acquire write lock (r_0 -> wr) *)
  | head_step_assign_na1 : forall h p v w,
    Fmap.indom h p ->
    Fmap.read h p = (w, lst_read 0) ->
    head_step h (passign (pval (vloc p)) (pval v)) (Fmap.update h p (w, lst_write)) (passign_na2 p v)

  (* Assign NA2: write value and release (wr -> r_0) *)
  | head_step_assign_na2 : forall h p v w,
    Fmap.indom h p ->
    Fmap.read h p = (w, lst_write) ->
    head_step h (passign_na2 p v) (Fmap.update h p (v, lst_read 0)) (pval vunit)

  (* === Pure computation rules === *)

  | head_step_add : forall h x y,
    head_step h (padd (pval (vint x)) (pval (vint y))) h (pval (vint (x + y)))

  | head_step_minus : forall h x y,
    head_step h (pminus (pval (vint x)) (pval (vint y))) h (pval (vint (x - y)))

  | head_step_fst1 : forall h x v,
    head_step h (pfst (pval (vconstr1 x v))) h (pval v)

  | head_step_fst2 : forall h x v1 v2,
    head_step h (pfst (pval (vconstr2 x v1 v2))) h (pval v1)

  | head_step_snd2 : forall h x v1 v2,
    head_step h (psnd (pval (vconstr2 x v1 v2))) h (pval v2)

  | head_step_fun : forall h x e,
    head_step h (pfun x e) h (pval (vfun x e))

  | head_step_fix : forall h xf x e,
    head_step h (pfix xf x e) h (pval (vfix xf x e))

  | head_step_app_fun : forall h v1 v2 x e,
    v1 = vfun x e ->
    head_step h (papp (pval v1) (pval v2)) h (subst x v2 e)

  | head_step_app_fix : forall h v1 v2 x e xf,
    v1 = vfix xf x e ->
    head_step h (papp (pval v1) (pval v2)) h (subst x v2 (subst xf v1 e))

  | head_step_if_true : forall h e1 e2,
    head_step h (pif (pval (vbool true)) e1 e2) h e1

  | head_step_if_false : forall h e1 e2,
    head_step h (pif (pval (vbool false)) e1 e2) h e2

  | head_step_let : forall h x v e2,
    head_step h (plet x (pval v) e2) h (subst x v e2)

  (* Par done: both branches are values, return as a pair *)
  | head_step_par_done : forall h v1 v2,
    head_step h (ppar (pval v1) (pval v2)) h (pval (vpair v1 v2))

  .

(** * Evaluation contexts *)
(* Evaluation contexts describe the position of the next sub-expression
   to evaluate. Used by step and pool_step. *)

Inductive ectx :=
  | ectx_hole
  | ectx_let (x: var) (E: ectx) (e2: expr)
  | ectx_app1 (E: ectx) (e2: expr)
  | ectx_app2 (v: val) (E: ectx)
  | ectx_ref (E: ectx)
  | ectx_deref (E: ectx)
  | ectx_assign1 (E: ectx) (e2: expr)
  | ectx_assign2 (v: val) (E: ectx)
  | ectx_add1 (E: ectx) (e2: expr)
  | ectx_add2 (v: val) (E: ectx)
  | ectx_minus1 (E: ectx) (e2: expr)
  | ectx_minus2 (v: val) (E: ectx)
  | ectx_fst (E: ectx)
  | ectx_snd (E: ectx)
  | ectx_if (E: ectx) (e1 e2: expr)
  | ectx_assert (E: ectx)
  | ectx_typetest (tg: tag) (E: ectx)
  | ectx_match (E: ectx) (cs: list (tag * expr))
  (* | ectx_join (E: ectx) *) (* commented out: replaced by ppar *)
  | ectx_par_l (E: ectx) (e2: expr)   (* step left branch of par, right unchanged *)
  | ectx_par_r (e1: expr) (E: ectx).  (* step right branch of par, left unchanged *)

Fixpoint fill (E: ectx) (e: expr) : expr :=
  match E with
  | ectx_hole => e
  | ectx_let x E' e2 => plet x (fill E' e) e2
  | ectx_app1 E' e2 => papp (fill E' e) e2
  | ectx_app2 v E' => papp (pval v) (fill E' e)
  | ectx_ref E' => pref (fill E' e)
  | ectx_deref E' => pderef (fill E' e)
  | ectx_assign1 E' e2 => passign (fill E' e) e2
  | ectx_assign2 v E' => passign (pval v) (fill E' e)
  | ectx_add1 E' e2 => padd (fill E' e) e2
  | ectx_add2 v E' => padd (pval v) (fill E' e)
  | ectx_minus1 E' e2 => pminus (fill E' e) e2
  | ectx_minus2 v E' => pminus (pval v) (fill E' e)
  | ectx_fst E' => pfst (fill E' e)
  | ectx_snd E' => psnd (fill E' e)
  | ectx_if E' e1 e2 => pif (fill E' e) e1 e2
  | ectx_assert E' => passert (fill E' e)
  | ectx_typetest tg E' => ptypetest tg (fill E' e)
  | ectx_match E' cs => pmatch (fill E' e) cs
  (* | ectx_join E' => pjoin (fill E' e) *) (* commented out: replaced by ppar *)
  | ectx_par_l E' e2 => ppar (fill E' e) e2
  | ectx_par_r e1 E' => ppar e1 (fill E' e)
  end.

(** Contextual step: a head_step inside an evaluation context. *)
Definition step (h: heap) (e: expr) (h': heap) (e': expr) : Prop :=
  exists E e_inner e_inner',
    e = fill E e_inner /\
    e' = fill E e_inner' /\
    head_step h e_inner h' e_inner'.

(** * Thread pools *)

Definition thread_id := nat.

Inductive thread_state :=
  | Running (e: expr)
  | Finished (v: val).

#[global]
Instance Inhab_thread_state : Inhab thread_state.
Proof. constructor. exists (Finished vunit). constructor. Qed.

Definition pool := fmap thread_id thread_state.

(** * Pool stepping *)
(* Pool-level reduction: picks a thread and either takes a normal step,
   performs a fork (spawning a new thread), a join (synchronizing with
   a finished thread), or finishes. *)

Inductive pool_step : heap -> pool -> heap -> pool -> Prop :=

  (* A thread takes a head step inside an evaluation context *)
  | pool_step_step : forall h h' tp tid E e_inner e_inner',
      Fmap.indom tp tid ->
      Fmap.read tp tid = Running (fill E e_inner) ->
      head_step h e_inner h' e_inner' ->
      pool_step h tp h' (Fmap.update tp tid (Running (fill E e_inner')))

  (* Fork/join removed: replaced by ppar (parallel composition)
  | pool_step_fork : forall h tp tid tid' E e,
      Fmap.indom tp tid ->
      Fmap.read tp tid = Running (fill E (pfork e)) ->
      ~ Fmap.indom tp tid' ->
      pool_step h tp h
        (Fmap.update
          (Fmap.update tp tid (Running (fill E (pval (vhandle tid')))))
          tid' (Running e))
  | pool_step_join : forall h tp tid tid' E v,
      Fmap.indom tp tid ->
      Fmap.read tp tid = Running (fill E (pjoin (pval (vhandle tid')))) ->
      Fmap.indom tp tid' ->
      Fmap.read tp tid' = Finished v ->
      pool_step h tp h
        (Fmap.update tp tid (Running (fill E (pval v))))
  *)

  (* A thread whose expression is a value becomes Finished *)
  | pool_step_finish : forall h tp tid v,
      Fmap.indom tp tid ->
      Fmap.read tp tid = Running (pval v) ->
      pool_step h tp h (Fmap.update tp tid (Finished v))
  .

(** * Race freedom *)
(* 
(* Access kinds for classifying heap accesses *)
Inductive access_kind := ARead | AWrite.

(* A thread is "holding a lock" on location p when it is between NA1 and NA2,
   i.e., it contains pderef_na2 p (read lock) or passign_na2 p v (write lock)
   somewhere in evaluation position. *)
Inductive holds_lock_on : expr -> loc -> access_kind -> Prop :=
  | holds_deref : forall E p,
      holds_lock_on (fill E (pderef_na2 p)) p ARead
  | holds_assign : forall E p v,
      holds_lock_on (fill E (passign_na2 p v)) p AWrite.

(* A thread "accesses" location p if it either holds a lock (between NA1/NA2)
   or is about to perform NA1 on p. *)
Inductive accesses_loc : expr -> loc -> access_kind -> Prop :=
  | access_holds_read : forall E p,
      accesses_loc (fill E (pderef_na2 p)) p ARead
  | access_holds_write : forall E p v,
      accesses_loc (fill E (passign_na2 p v)) p AWrite
  | access_attempts_read : forall E p,
      accesses_loc (fill E (pderef (pval (vloc p)))) p ARead
  | access_attempts_write : forall E p v,
      accesses_loc (fill E (passign (pval (vloc p)) (pval v))) p AWrite.

(* A data race exists when two different threads both access the same location
   and at least one access is a write. *)
Definition data_race (tp: pool) : Prop :=
  exists tid1 tid2 e1 e2 p ak1 ak2,
    tid1 <> tid2 /\
    Fmap.indom tp tid1 /\
    Fmap.indom tp tid2 /\
    Fmap.read tp tid1 = Running e1 /\
    Fmap.read tp tid2 = Running e2 /\
    accesses_loc e1 p ak1 /\
    accesses_loc e2 p ak2 /\
    (ak1 = AWrite \/ ak2 = AWrite). *)

(* A thread is stuck when it wants to perform NA1 but the lock state
   of the target location prevents it. *)
Inductive thread_stuck : heap -> expr -> Prop :=
  (* Load finds write lock *)
  | stuck_deref_write : forall h E p w,
      Fmap.indom h p ->
      Fmap.read h p = (w, lst_write) ->
      thread_stuck h (fill E (pderef (pval (vloc p))))
  (* Store finds active readers *)
  | stuck_assign_read : forall h E p v w n,
      Fmap.indom h p ->
      Fmap.read h p = (w, lst_read (S n)) ->
      thread_stuck h (fill E (passign (pval (vloc p)) (pval v)))
  (* Store finds write lock *)
  | stuck_assign_write : forall h E p v w,
      Fmap.indom h p ->
      Fmap.read h p = (w, lst_write) ->
      thread_stuck h (fill E (passign (pval (vloc p)) (pval v))).

(* A pool is stuck when some running thread is stuck. *)
Definition pool_stuck (h: heap) (tp: pool) : Prop :=
  exists tid e,
    Fmap.indom tp tid /\
    Fmap.read tp tid = Running e /\
    thread_stuck h e.

(* Reflexive-transitive closure of pool_step. *)
Inductive pool_steps : heap -> pool -> heap -> pool -> Prop :=
  | pool_steps_refl : forall h tp,
      pool_steps h tp h tp
  | pool_steps_trans : forall h1 h2 h3 tp1 tp2 tp3,
      pool_step h1 tp1 h2 tp2 ->
      pool_steps h2 tp2 h3 tp3 ->
      pool_steps h1 tp1 h3 tp3.

(* The lock invariant states that heap lock states are consistent with
   what threads are actually doing:
   - lst_write means some thread holds a write lock
   - lst_read (S n) means some thread holds a read lock
   - threads only hold locks on existing locations *)
(* Definition lock_invariant (h: heap) (tp: pool) : Prop :=
  (forall p w, Fmap.indom h p -> Fmap.read h p = (w, lst_write) ->
    exists tid e, Fmap.indom tp tid /\ Fmap.read tp tid = Running e /\
      holds_lock_on e p AWrite) /\
  (forall p w n, Fmap.indom h p -> Fmap.read h p = (w, lst_read (S n)) ->
    exists tid e, Fmap.indom tp tid /\ Fmap.read tp tid = Running e /\
      holds_lock_on e p ARead) /\
  (forall tid e p ak, Fmap.indom tp tid -> Fmap.read tp tid = Running e ->
    holds_lock_on e p ak -> Fmap.indom h p). *)

(** * Phase 5: Small-step safety, triples, and data race freedom *)

(* Definition no_locks_held (e: expr) : Prop :=
  forall p ak, ~ holds_lock_on e p ak. *)

(** Coinductive safety for thread pools (Leroy-style).
    A pool is safe if either:
    - All threads are finished, or
    - No thread is stuck AND every successor is safe. *)
CoInductive pool_safe : heap -> pool -> Prop :=
  | pool_safe_done : forall h tp,
      (forall tid, Fmap.indom tp tid ->
        exists v, Fmap.read tp tid = Finished v) ->
      pool_safe h tp
  | pool_safe_step : forall h tp,
      ~ pool_stuck h tp ->
      (forall h' tp', pool_step h tp h' tp' -> pool_safe h' tp') ->
      pool_safe h tp.


(** Coinductive safety with frame quantification (Leroy/Vafeiadis style).
    [safe_ss h e Q] means: expression [e] is safe with private heap [h]
    and postcondition [Q]. The step case quantifies over all frame heaps [hf],
    so the frame rule comes for free. *)
CoInductive safe_ss : heap -> expr -> (val -> hprop) -> Prop :=
  | safe_ss_val : forall h v Q,
      Q v h ->
      safe_ss h (pval v) Q
  | safe_ss_step : forall h e Q,
      (forall v, e <> pval v) ->
      (forall hf, Fmap.disjoint h hf ->
        ~ thread_stuck (Fmap.union h hf) e) ->
      (forall hf h' e', Fmap.disjoint h hf ->
        step (Fmap.union h hf) e h' e' ->
        exists h1', Fmap.disjoint h1' hf /\
          h' = Fmap.union h1' hf /\
          safe_ss h1' e' Q) ->
      safe_ss h e Q
  (* Fork/join removed: replaced by safe_ss_par
  | safe_ss_fork : forall h_child h_parent E e_body Q, ...
  | safe_ss_join : forall h E tid Q, ...
  *)
  (** Parallel composition: split heap between two branches.
      Disjointness guarantees no data race between branches. *)
  | safe_ss_par : forall h1 h2 e1 e2 Q1 Q2 Q,
      Fmap.disjoint h1 h2 ->
      safe_ss h1 e1 Q1 ->
      safe_ss h2 e2 Q2 ->
      (forall v1 v2 h1' h2',
        Fmap.disjoint h1' h2' ->
        Q1 v1 h1' -> Q2 v2 h2' ->
        Q (vpair v1 v2) (Fmap.union h1' h2')) ->
      safe_ss (Fmap.union h1 h2) (ppar e1 e2) Q.



(** Triples for the small-step concurrent semantics.
    [triple_ss H Q e] says: if the initial heap satisfies H,
    then running e as the sole thread in a pool is safe. *)
Definition triple_ss (H : hprop) (Q : val -> hprop) (e : expr) : Prop :=
  forall h, H h -> safe_ss h e Q.

(** ** Structural rules for triple_ss *)

(** Consequence: strengthen precondition, weaken postcondition. *)
Lemma safe_ss_conseq : forall h e Q1 Q2,
  safe_ss h e Q1 ->
  Q1 ===> Q2 ->
  safe_ss h e Q2.
Proof.
  cofix IH.
  intros h e Q1 Q2 Hsafe HQ.
  destruct Hsafe as [h0 v Q0 HQ0
                    | h0 e0 Q0 Hnotval Hnotstuck Hsteps
                    | h01 h02 e01 e02 Q01 Q02 Q0 Hdisj Hs1 Hs2 Hcomb].
  - (* val *)
    apply safe_ss_val. apply HQ. exact HQ0.
  - (* step *)
    apply safe_ss_step.
    + exact Hnotval.
    + exact Hnotstuck.
    + intros hf h' e' Hdisj Hstep.
      destruct (Hsteps hf h' e' Hdisj Hstep) as (h1' & Hdisj' & Heq & Hsafe').
      exists h1'. split; [exact Hdisj' | split; [exact Heq |]].
      eapply IH; [exact Hsafe' | exact HQ].
  - (* par *)
    eapply safe_ss_par.
    + exact Hdisj.
    + exact Hs1.
    + exact Hs2.
    + intros v1 v2 h1' h2' Hdisj' HQ1 HQ2.
      apply HQ. exact (Hcomb v1 v2 h1' h2' Hdisj' HQ1 HQ2).
Qed.

Lemma triple_ss_conseq : forall H1 H2 Q1 Q2 e,
  triple_ss H1 Q1 e ->
  H2 ==> H1 ->
  Q1 ===> Q2 ->
  triple_ss H2 Q2 e.
Proof.
  unfold triple_ss. intros H1 H2 Q1 Q2 e Hsafe HH HQ h H2h.
  apply HH in H2h.
  apply safe_ss_conseq with Q1.
  - apply Hsafe. exact H2h.
  - exact HQ.
Qed.



(** ** Step and stuck inversion lemmas *)
(** These decompose [step] and [thread_stuck] for specific expression forms,
    avoiding manual reasoning about evaluation contexts in every triple proof. *)

(** A value cannot step. *)
Lemma step_val_inv : forall h v h' e',
  step h (pval v) h' e' -> False.
Proof.
  intros h v h' e' (E & ei & ei' & Hfill & _ & Hhs).
  destruct E; simpl in Hfill; try discriminate.
  (* E = ectx_hole: ei = pval v, but no head_step has pval as input *)
  subst ei. inversion Hhs.
Qed.

(** A value is never stuck. *)
Lemma stuck_val_inv : forall h v,
  thread_stuck h (pval v) -> False.
Proof.
  intros h v Hstuck.
  inversion Hstuck; subst; destruct E; simpl in *; discriminate.
Qed.

(** Inverting [step] on [plet x e1 e2]. *)
Lemma step_plet_inv : forall h x e1 e2 h' e',
  step h (plet x e1 e2) h' e' ->
  (* e1 steps inside the let *)
  (exists e1', step h e1 h' e1' /\ e' = plet x e1' e2) \/
  (* e1 is a value: head_step_let fires *)
  (exists v, e1 = pval v /\ e' = subst x v e2 /\ h' = h).
Proof.
  intros h x e1 e2 h' e' (E & ei & ei' & Hfill & Hfill' & Hhs).
  destruct E; simpl in Hfill; try discriminate.
  - (* E = ectx_hole: ei = plet x e1 e2 is the redex *)
    subst ei. simpl in Hfill'. subst e'.
    inversion Hhs; subst.
    right. exists v. auto.
  - (* E = ectx_let x0 E' e0: step is inside e1 *)
    injection Hfill. intros He2_eq He1_eq Hx_eq. subst.
    left. exists (fill E ei').
    split.
    + exists E, ei, ei'. auto.
    + simpl. reflexivity.
Qed.

(** Inverting [thread_stuck] on [plet x e1 e2]. *)
Lemma stuck_plet_inv : forall h x e1 e2,
  thread_stuck h (plet x e1 e2) ->
  thread_stuck h e1.
Proof.
  intros h x e1 e2 Hstuck.
  inversion Hstuck; subst;
    match goal with
    | H : fill ?E _ = plet _ _ _ |- _ =>
      destruct E; simpl in H; try discriminate;
      injection H; intros; subst
    end.
  - eapply stuck_deref_write; eauto.
  - eapply stuck_assign_read; eauto.
  - eapply stuck_assign_write; eauto.
Qed.

(** Helper: [fill E e] can only be [pval] if [E = ectx_hole]. *)
Lemma fill_not_pval : forall E ei v,
  fill E ei = pval v -> E = ectx_hole.
Proof.
  intros. destruct E; simpl in *; try discriminate. reflexivity.
Qed.

(** Helper: [fill E e = pval v] implies [E = ectx_hole] and [e = pval v]. *)
Lemma fill_pval_inv : forall E e v,
  fill E e = pval v -> E = ectx_hole /\ e = pval v.
Proof.
  intros. destruct E; simpl in *; try discriminate.
  split; [reflexivity | exact H].
Qed.

Lemma fill_pval_inv' : forall E e v,
  pval v = fill E e -> E = ectx_hole /\ e = pval v.
Proof.
  intros. symmetry in H. apply fill_pval_inv. exact H.
Qed.

(** Inverting [step] on [pif (pval (vbool b)) e1 e2]. *)
Lemma step_pif_inv : forall h b e1 e2 h' e',
  step h (pif (pval (vbool b)) e1 e2) h' e' ->
  h' = h /\ e' = (if b then e1 else e2).
Proof.
  intros h b e1 e2 h' e' (E & ei & ei' & Hfill & Hfill' & Hhs).
  destruct E; simpl in Hfill; try discriminate.
  - subst ei. simpl in Hfill'. subst e'.
    inversion Hhs; subst; auto.
  - (* ectx_if: fill E ei = pval (vbool b), so E = ectx_hole and ei = pval ... *)
    injection Hfill. intros _ _ Hfp.
    apply fill_pval_inv' in Hfp. destruct Hfp. subst.
    simpl in *. inversion Hhs.
Qed.

(** Inverting [thread_stuck] on [pif (pval b) e1 e2]. *)
Lemma stuck_pif_inv : forall h b e1 e2,
  thread_stuck h (pif (pval b) e1 e2) -> False.
Proof.
  intros h b e1 e2 Hstuck.
  inversion Hstuck; subst;
    destruct E; simpl in *; try discriminate;
    destruct E; simpl in *; discriminate.
Qed.

(** Inverting [step] on [papp (pval v1) (pval v2)]. *)
Lemma step_papp_inv : forall h v1 v2 h' e',
  step h (papp (pval v1) (pval v2)) h' e' ->
  h' = h /\
  ((exists x e, v1 = vfun x e /\ e' = subst x v2 e) \/
   (exists xf x e, v1 = vfix xf x e /\ e' = subst x v2 (subst xf v1 e))).
Proof.
  intros h v1 v2 h' e' (E & ei & ei' & Hfill & Hfill' & Hhs).
  destruct E; simpl in Hfill; try discriminate.
  - subst ei. simpl in Hfill'. subst e'.
    inversion Hhs; subst; split; auto.
    + left. eauto.
    + right. eauto.
  - (* ectx_app1: pval v1 = fill E ei *)
    injection Hfill. intros _ Hfp.
    apply fill_pval_inv' in Hfp. destruct Hfp. subst. simpl in *. inversion Hhs.
  - (* ectx_app2: pval v2 = fill E ei *)
    injection Hfill. intros Hfp _.
    apply fill_pval_inv' in Hfp. destruct Hfp. subst. simpl in *. inversion Hhs.
Qed.

(** Inverting [thread_stuck] on [papp (pval v1) (pval v2)]. *)
Lemma stuck_papp_inv : forall h v1 v2,
  thread_stuck h (papp (pval v1) (pval v2)) -> False.
Proof.
  intros h v1 v2 Hstuck.
  inversion Hstuck; subst;
    destruct E; simpl in *; try discriminate;
    destruct E; simpl in *; discriminate.
Qed.

(** Inverting [step] on [pderef (pval (vloc p))]. *)
Lemma step_pderef_inv : forall h p h' e',
  step h (pderef (pval (vloc p))) h' e' ->
  exists v n,
    Fmap.indom h p /\
    Fmap.read h p = (v, lst_read n) /\
    h' = Fmap.update h p (v, lst_read (S n)) /\
    e' = pderef_na2 p.
Proof.
  intros h p h' e' (E & ei & ei' & Hfill & Hfill' & Hhs).
  destruct E; simpl in Hfill; try discriminate.
  - subst ei. simpl in Hfill'. subst e'.
    inversion Hhs; subst. exists v, n. auto.
  - injection Hfill. intros Hfp.
    apply fill_pval_inv' in Hfp. destruct Hfp. subst.
    simpl in *. inversion Hhs.
Qed.

(** [pderef (pval (vloc p))] is stuck only with a write lock. *)
Lemma stuck_pderef_inv : forall h p,
  thread_stuck h (pderef (pval (vloc p))) ->
  exists w, Fmap.indom h p /\ Fmap.read h p = (w, lst_write).
Proof.
  intros h p Hstuck.
  remember (pderef (pval (vloc p))) as e eqn:He.
  destruct Hstuck;
    destruct E; simpl in He; try discriminate;
    try (destruct E; simpl in *; discriminate).
  injection He. intros; subst. exists w. auto.
Qed.

(** Inverting [step] on [pderef_na2 p]. *)
Lemma step_pderef_na2_inv : forall h p h' e',
  step h (pderef_na2 p) h' e' ->
  exists v n,
    Fmap.indom h p /\
    Fmap.read h p = (v, lst_read (S n)) /\
    h' = Fmap.update h p (v, lst_read n) /\
    e' = pval v.
Proof.
  intros h p h' e' (E & ei & ei' & Hfill & Hfill' & Hhs).
  destruct E; simpl in Hfill; try discriminate.
  - subst ei. simpl in Hfill'. subst e'.
    inversion Hhs; subst. exists v, n. auto.
Qed.

(** [pderef_na2 p] is never stuck. *)
Lemma stuck_pderef_na2_inv : forall h p,
  thread_stuck h (pderef_na2 p) -> False.
Proof.
  intros h p Hstuck.
  inversion Hstuck; subst;
    destruct E; simpl in *; discriminate.
Qed.

(** Inverting [step] on [passign (pval (vloc p)) (pval v)]. *)
Lemma step_passign_inv : forall h p v h' e',
  step h (passign (pval (vloc p)) (pval v)) h' e' ->
  exists w,
    Fmap.indom h p /\
    Fmap.read h p = (w, lst_read 0) /\
    h' = Fmap.update h p (w, lst_write) /\
    e' = passign_na2 p v.
Proof.
  intros h p v h' e' (E & ei & ei' & Hfill & Hfill' & Hhs).
  destruct E; simpl in Hfill; try discriminate.
  - subst ei. simpl in Hfill'. subst e'.
    inversion Hhs; subst. exists w. auto.
  - injection Hfill. intros _ Hfp.
    apply fill_pval_inv' in Hfp. destruct Hfp. subst.
    simpl in *. inversion Hhs.
  - injection Hfill. intros Hfp _.
    apply fill_pval_inv' in Hfp. destruct Hfp. subst.
    simpl in *. inversion Hhs.
Qed.

(** [passign (pval (vloc p)) (pval v)] is stuck only with read/write locks. *)
Lemma stuck_passign_inv : forall h p v,
  thread_stuck h (passign (pval (vloc p)) (pval v)) ->
  Fmap.indom h p /\
  ((exists w n, Fmap.read h p = (w, lst_read (S n))) \/
   (exists w, Fmap.read h p = (w, lst_write))).
Proof.
  intros h p v Hstuck.
  remember (passign (pval (vloc p)) (pval v)) as e eqn:He.
  destruct Hstuck;
    destruct E; simpl in He; try discriminate;
    try (destruct E; simpl in *; discriminate).
  - (* stuck_assign_read with ectx_hole *)
    injection He. intros; subst. split; auto. left. eauto.
  - (* stuck_assign_write with ectx_hole *)
    injection He. intros; subst. split; auto. right. eauto.
Qed.

(** Inverting [step] on [passign_na2 p v]. *)
Lemma step_passign_na2_inv : forall h p v h' e',
  step h (passign_na2 p v) h' e' ->
  exists w,
    Fmap.indom h p /\
    Fmap.read h p = (w, lst_write) /\
    h' = Fmap.update h p (v, lst_read 0) /\
    e' = pval vunit.
Proof.
  intros h p v h' e' (E & ei & ei' & Hfill & Hfill' & Hhs).
  destruct E; simpl in Hfill; try discriminate.
  - subst ei. simpl in Hfill'. subst e'.
    inversion Hhs; subst. exists w. auto.
Qed.

(** [passign_na2 p v] is never stuck. *)
Lemma stuck_passign_na2_inv : forall h p v,
  thread_stuck h (passign_na2 p v) -> False.
Proof.
  intros h p v Hstuck.
  inversion Hstuck; subst;
    destruct E; simpl in *; discriminate.
Qed.

(** Inverting [step] on [pref (pval v)]. *)
Lemma step_pref_inv : forall h v h' e',
  step h (pref (pval v)) h' e' ->
  exists p, ~ Fmap.indom h p /\
    h' = Fmap.update h p (v, lst_read 0) /\
    e' = pval (vloc p).
Proof.
  intros h v h' e' (E & ei & ei' & Hfill & Hfill' & Hhs).
  destruct E; simpl in Hfill; try discriminate.
  - (* ectx_hole *)
    subst ei. simpl in Hfill'. subst e'.
    inversion Hhs; subst. exists p. auto.
  - (* ectx_ref E': fill E' ei = pval v, so E' = ectx_hole *)
    injection Hfill. intros Hfp.
    apply fill_pval_inv' in Hfp. destruct Hfp. subst.
    simpl in *. inversion Hhs.
Qed.

(** [pref (pval v)] is never stuck. *)
Lemma stuck_pref_inv : forall h v,
  thread_stuck h (pref (pval v)) -> False.
Proof.
  intros h v Hstuck.
  inversion Hstuck; subst;
    destruct E; simpl in *; try discriminate;
    destruct E; simpl in *; discriminate.
Qed.


(** ** Rules for program constructs *)

(** A value is immediately safe: the single thread can finish. *)
Lemma triple_ss_val : forall H Q v,
  H ==> Q v ->
  triple_ss H Q (pval v).
Proof.
  unfold triple_ss.
  introv HQ.
  intros h Hh.
  apply safe_ss_val.
  apply HQ. exact Hh.
Qed.


(** Let: sequential composition.
    If e1 is safe with postcondition Q1,
    and for every result r of e1, e2[r/x] is safe with postcondition Q2,
    then [let x = e1 in e2] is safe. *)
    

(** Helper: if e1 is safe with Q1, and Q1 feeds into e2, then let is safe. *)
Lemma safe_ss_let : forall h x e1 e2 Q1 Q2,
  safe_ss h e1 Q1 ->
  (forall v h', Q1 v h' -> safe_ss h' (subst x v e2) Q2) ->
  safe_ss h (plet x e1 e2) Q2.
Proof.
  cofix IH.
  intros h x e1 e2 Q1 Q2 Hsafe He2.
  destruct Hsafe as [h0 v Q1' HQ1
                    | h0 e1' Q1' Hnotval Hnotstuck Hsteps
                    | h01 h02 e01 e02 Q01 Q02 Q1' Hdisj Hs1 Hs2 Hcomb].
  - (* e1 = pval v, Q1 v h holds — one more step to subst x v e2 *)
    apply safe_ss_step.
    + intros v' Habs. discriminate.
    + intros hf Hd Hstuck. apply stuck_plet_inv in Hstuck.
      eapply stuck_val_inv. eauto.
    + intros hf h' e' Hd Hstep.
      apply step_plet_inv in Hstep.
      destruct Hstep as [(e1' & Hstep1 & Heq) |
                         (v' & Heq1 & Heq2 & Heqh)].
      * (* pval v stepped — impossible *)
        exfalso. eapply step_val_inv. exact Hstep1.
      * (* head_step_let: e' = subst x v' e2 *)
        injection Heq1. intro. subst v' e' h'.
        exists h0. split; [exact Hd | split; [reflexivity |]].
        apply He2. exact HQ1.
  - (* e1 can step — step inside the let context *)
    apply safe_ss_step.
    + intros v Habs. discriminate.
    + intros hf Hd Hstuck. apply stuck_plet_inv in Hstuck.
      apply (Hnotstuck hf Hd). assumption.
    + intros hf h' e' Hd Hstep.
      apply step_plet_inv in Hstep.
      destruct Hstep as [(e1'' & Hstep1 & Heq) |
                         (v' & Heq1 & Heq2 & Heqh)].
      * (* e1' stepped to e1'' *)
        subst e'.
        destruct (Hsteps hf _ _ Hd Hstep1) as (h1' & Hd' & Heqh' & Hsafe').
        exists h1'. split; [exact Hd' | split; [exact Heqh' |]].
        apply IH with Q1'.
        -- exact Hsafe'.
        -- exact He2.
      * (* e1' = pval v' — contradicts Hnotval *)
        exfalso. apply (Hnotval v'). exact Heq1.
  - (* e1 = ppar e01 e02 — par inside let: requires step-through infrastructure.
       Mathematical argument: ppar e01 e02 runs to vpair v1 v2 via par steps inside
       ectx_let x ectx_hole e2. Each step preserves safe_ss_par invariant on sub-expressions.
       When both branches finish, head_step_par_done fires, then head_step_let fires,
       giving subst x (vpair v1 v2) e2 which is safe by He2 ∘ Hcomb.
       Blocked by: need safe_ss_not_stuck helper and par-step extraction from safe_ss_par. *)
Admitted.

Lemma triple_ss_let : forall H Q1 Q2 x e1 e2,
  triple_ss H Q1 e1 ->
  (forall v, triple_ss (Q1 v) Q2 (subst x v e2)) ->
  triple_ss H Q2 (plet x e1 e2).
Proof.
  unfold triple_ss. intros H Q1 Q2 x e1 e2 He1 He2 h Hh.
  eapply safe_ss_let.
  - exact (He1 h Hh).
  - intros v h' HQ1. exact (He2 v h' HQ1).
Qed.


(** If-then-else. *)
Lemma triple_ss_if : forall H Q (b: bool) e1 e2,
  triple_ss H Q (if b then e1 else e2) ->
  triple_ss H Q (pif (pval (vbool b)) e1 e2).
Proof.
  unfold triple_ss. intros H Q b e1 e2 Hbranch h Hh.
  apply safe_ss_step.
  - (* pif is not a value *)
    intros v Habs. discriminate.
  - (* pif with value condition is not stuck *)
    intros hf Hdisj Hstuck. eapply stuck_pif_inv. exact Hstuck.
  - (* the only step reduces to the chosen branch; heap is unchanged *)
    intros hf h' e' Hdisj Hstep.
    apply step_pif_inv in Hstep.
    destruct Hstep as [Heqh Heqe]. subst h' e'.
    exists h. split; [exact Hdisj | split; [reflexivity |]].
    apply Hbranch. exact Hh.
Qed.

(** Function application. *)
Lemma triple_ss_app_fun : forall H Q v1 v2 x e,
  v1 = vfun x e ->
  triple_ss H Q (subst x v2 e) ->
  triple_ss H Q (papp (pval v1) (pval v2)).
Proof.
  unfold triple_ss. intros H Q v1 v2 x e Hv1 Hbody h Hh.
  apply safe_ss_step.
  - intros v Habs. discriminate.
  - intros hf Hdisj Hstuck. eapply stuck_papp_inv. exact Hstuck.
  - (* heap is unchanged; step fires on union h hf *)
    intros hf h' e' Hdisj Hstep.
    apply step_papp_inv in Hstep.
    destruct Hstep as [Heqh [[x0 [eb [Hfun Heqe]]] | [xf0 [x0 [eb [Hfix _]]]]]].
    + (* vfun case *)
      subst. injection Hfun. intros. subst.
      exists h. split; [exact Hdisj | split; [reflexivity |]].
      apply Hbody. exact Hh.
    + (* vfix case — contradicts v1 = vfun *)
      subst. discriminate.
Qed.

Lemma triple_ss_app_fix : forall H Q v1 v2 xf x e,
  v1 = vfix xf x e ->
  triple_ss H Q (subst x v2 (subst xf v1 e)) ->
  triple_ss H Q (papp (pval v1) (pval v2)).
Proof.
  unfold triple_ss. intros H Q v1 v2 xf x e Hv1 Hbody h Hh.
  apply safe_ss_step.
  - intros v Habs. discriminate.
  - intros hf Hdisj Hstuck. eapply stuck_papp_inv. exact Hstuck.
  - (* heap is unchanged; step fires on union h hf *)
    intros hf h' e' Hdisj Hstep.
    apply step_papp_inv in Hstep.
    destruct Hstep as [Heqh [[x0 [eb [Hfun _]]] | [xf0 [x0 [eb [Hfix Heqe]]]]]].
    + (* vfun case — contradicts v1 = vfix *)
      subst. discriminate.
    + (* vfix case *)
      subst. injection Hfix. intros. subst.
      exists h. split; [exact Hdisj | split; [reflexivity |]].
      apply Hbody. exact Hh.
Qed.

(** Allocation: [ref v] produces a fresh location with lock state [lst_read 0]. *)
Lemma triple_ss_ref : forall H Q v,
  (forall p, ~ Fmap.indom H p ->
    triple_ss (fun h => h = Fmap.update H p (v, lst_read 0)) Q (pval (vloc p))) ->
  triple_ss (fun h => h = H) Q (pref (pval v)).
Proof.
  unfold triple_ss. intros H Q v Hpost h Heq. subst h.
  apply safe_ss_step.
  - intros v' Habs. discriminate.
  - intros hf Hdisj Hstuck. eapply stuck_pref_inv. exact Hstuck.
  - (* pref allocates a fresh p in union H hf; split the update across the frame *)
    intros hf h' e' Hdisj Hstep.
    apply step_pref_inv in Hstep.
    destruct Hstep as (p & Hfresh & Heqh & Heqe). subst h' e'.
    (* Hfresh : ~ indom (union H hf) p *)
    assert (Hfresh_H  : ~ Fmap.indom H  p).
    { intro Hin. apply Hfresh. apply Fmap.indom_union_l. exact Hin. }
    assert (Hfresh_hf : ~ Fmap.indom hf p).
    { intro Hin. apply Hfresh. apply Fmap.indom_union_r. exact Hin. }
    exists (Fmap.update H p (v, lst_read 0)).
    split.
    + apply Fmap.disjoint_update_not_r; [exact Hdisj | exact Hfresh_hf].
    + split.
      * apply update_union_not_r. exact Hfresh_hf.
      * apply Hpost. exact Hfresh_H. reflexivity.
Qed.

(** Dereference: reads value through NA1 + NA2 two-phase protocol.
    Requires the location to be in read-lock-free state [lst_read n]. *)
Lemma triple_ss_deref : forall H Q p v n,
  Fmap.indom H p ->
  Fmap.read H p = (v, lst_read n) ->
  (fun h => h = H) ==> Q v ->
  triple_ss (fun h => h = H) Q (pderef (pval (vloc p))).
Proof.
  unfold triple_ss. intros H Q p v n Hindom Hread HQ h Heq. subst h.
  (* Step 1: NA1 — acquire read lock *)
  apply safe_ss_step.
  - intros v' Habs. discriminate.
  - (* read H p is lst_read, so union H hf also reads lst_read — not stuck *)
    intros hf Hdisj Hstuck. apply stuck_pderef_inv in Hstuck.
    destruct Hstuck as (w & _ & Hrd).
    assert (Hread_union : Fmap.read (Fmap.union H hf) p = (v, lst_read n)).
    { transitivity (Fmap.read H p). apply read_union_l. exact Hindom. exact Hread. }
    assert (Habs : (v, lst_read n) = (w, lst_write)) by (rewrite <- Hread_union; exact Hrd).
    discriminate.
  - (* NA1 steps on union H hf; split update into union(update H) hf *)
    intros hf h' e' Hdisj Hstep.
    apply step_pderef_inv in Hstep.
    destruct Hstep as (v0 & n0 & Hindom0 & Hread0 & Heqh & Heqe).
    assert (Htmp : (v, lst_read n) = (v0, lst_read n0)).
    { assert (Hread_union : Fmap.read (Fmap.union H hf) p = (v, lst_read n)).
      { transitivity (Fmap.read H p). apply read_union_l. exact Hindom. exact Hread. }
      rewrite <- Hread_union. exact Hread0. }
    injection Htmp. intros. subst v0 n0. subst h' e'.
    exists (Fmap.update H p (v, lst_read (S n))).
    split.
    + apply Fmap.disjoint_update_l; [exact Hdisj | exact Hindom].
    + split.
      * apply update_union_l. exact Hindom.
      * (* Step 2: NA2 — release read lock and return value *)
        apply safe_ss_step.
        -- intros v' Habs. discriminate.
        -- intros hf2 Hdisj2 Hstuck. eapply stuck_pderef_na2_inv. exact Hstuck.
        -- intros hf2 h'' e'' Hdisj2 Hstep2.
           apply step_pderef_na2_inv in Hstep2.
           destruct Hstep2 as (v1 & n1 & Hindom1 & Hread1 & Heqh' & Heqe').
           assert (Hindom_h1' : Fmap.indom (Fmap.update H p (v, lst_read (S n))) p)
             by apply indom_update.
           assert (Hread_h1' : Fmap.read (Fmap.update H p (v, lst_read (S n))) p
                              = (v, lst_read (S n)))
             by apply fmap_read_update.
           assert (Htmp2 : (v, lst_read (S n)) = (v1, lst_read (S n1))).
           { assert (H2 : Fmap.read (Fmap.union (Fmap.update H p (v, lst_read (S n))) hf2) p
                        = (v, lst_read (S n))).
             { transitivity (Fmap.read (Fmap.update H p (v, lst_read (S n))) p).
               apply read_union_l. exact Hindom_h1'. exact Hread_h1'. }
             rewrite <- H2. exact Hread1. }
           injection Htmp2. intros. subst v1 n1. subst h'' e''.
           exists (Fmap.update (Fmap.update H p (v, lst_read (S n))) p (v, lst_read n)).
           split.
           ++ apply Fmap.disjoint_update_l; [exact Hdisj2 | exact Hindom_h1'].
           ++ split.
              ** apply update_union_l. exact Hindom_h1'.
              ** apply safe_ss_val. apply HQ. simpl.
                 rewrite update_precedence.
                 rewrite <- Hread. apply fmap_update_read. exact Hindom.
Qed.

(** Assignment: writes value through NA1 + NA2 two-phase protocol.
    Requires the location to be in unlocked state [lst_read 0]. *)
Lemma triple_ss_assign : forall H Q p v w,
  Fmap.indom H p ->
  Fmap.read H p = (w, lst_read 0) ->
  (fun h => h = Fmap.update H p (v, lst_read 0)) ==> Q vunit ->
  triple_ss (fun h => h = H) Q (passign (pval (vloc p)) (pval v)).
Proof.
  unfold triple_ss. intros H Q p v w Hindom Hread HQ h Heq. subst h.
  (* Step 1: NA1 — acquire write lock *)
  apply safe_ss_step.
  - intros v' Habs. discriminate.
  - (* read H p is lst_read 0, so union H hf is not stuck for assign *)
    intros hf Hdisj Hstuck. apply stuck_passign_inv in Hstuck.
    assert (Hread_union : Fmap.read (Fmap.union H hf) p = (w, lst_read 0)).
    { transitivity (Fmap.read H p). apply read_union_l. exact Hindom. exact Hread. }
    destruct Hstuck as (_ & [[w0 [n0 Hrd]] | [w0 Hrd]]);
      [ assert (Htmp : (w, lst_read 0) = (w0, lst_read (S n0)))
          by (rewrite <- Hread_union; exact Hrd)
      | assert (Htmp : (w, lst_read 0) = (w0, lst_write))
          by (rewrite <- Hread_union; exact Hrd) ];
      discriminate.
  - (* NA1 steps on union H hf; split update into union(update H) hf *)
    intros hf h' e' Hdisj Hstep.
    apply step_passign_inv in Hstep.
    destruct Hstep as (w0 & Hindom0 & Hread0 & Heqh & Heqe).
    assert (Htmp : (w, lst_read 0) = (w0, lst_read 0)).
    { assert (Hread_union : Fmap.read (Fmap.union H hf) p = (w, lst_read 0)).
      { transitivity (Fmap.read H p). apply read_union_l. exact Hindom. exact Hread. }
      rewrite <- Hread_union. exact Hread0. }
    injection Htmp. intros. subst w0. subst h' e'.
    exists (Fmap.update H p (w, lst_write)).
    split.
    + apply Fmap.disjoint_update_l; [exact Hdisj | exact Hindom].
    + split.
      * apply update_union_l. exact Hindom.
      * (* Step 2: NA2 — write value and release *)
        apply safe_ss_step.
        -- intros v' Habs. discriminate.
        -- intros hf2 Hdisj2 Hstuck. eapply stuck_passign_na2_inv. exact Hstuck.
        -- intros hf2 h'' e'' Hdisj2 Hstep2.
           apply step_passign_na2_inv in Hstep2.
           destruct Hstep2 as (w1 & Hindom1 & Hread1 & Heqh' & Heqe').
           assert (Hindom_h1' : Fmap.indom (Fmap.update H p (w, lst_write)) p)
             by apply indom_update.
           assert (Hread_h1' : Fmap.read (Fmap.update H p (w, lst_write)) p = (w, lst_write))
             by apply fmap_read_update.
           assert (Htmp2 : (w, lst_write) = (w1, lst_write)).
           { assert (H2 : Fmap.read (Fmap.union (Fmap.update H p (w, lst_write)) hf2) p
                        = (w, lst_write)).
             { transitivity (Fmap.read (Fmap.update H p (w, lst_write)) p).
               apply read_union_l. exact Hindom_h1'. exact Hread_h1'. }
             rewrite <- H2. exact Hread1. }
           injection Htmp2. intros. subst w1. subst h'' e''.
           exists (Fmap.update (Fmap.update H p (w, lst_write)) p (v, lst_read 0)).
           split.
           ++ apply Fmap.disjoint_update_l; [exact Hdisj2 | exact Hindom_h1'].
           ++ split.
              ** apply update_union_l. exact Hindom_h1'.
              ** apply safe_ss_val.
                 apply HQ. simpl.
                 rewrite update_precedence. reflexivity.
Qed.

(* (** Fork: splits heap ownership. The child gets H_child, the parent keeps H_parent.
    Disjointness of hstar guarantees no two threads share mutable state. *)
Lemma triple_ss_fork : forall H_child H_parent Q e_body,
  triple_ss H_child (fun _ => \[]) e_body ->
  (forall tid, H_parent ==> Q (vhandle tid)) ->
  triple_ss (H_child \* H_parent) Q (pfork e_body).
Proof.
  unfold triple_ss.
  intros H_child H_parent Q e_body Hchild HHQ h Hh.
  destruct Hh as (hc & hp & HHc & HHp & Hdisj & ->).
  apply (safe_ss_fork ectx_hole).
  - exact Hdisj.
  - exact (Hchild hc HHc).
  - intros tid.
    simpl.
    apply safe_ss_val.
    exact (HHQ tid hp HHp).
Qed.

(** Join: synchronize with a finished thread, recovering its result. *)
Lemma triple_ss_join : forall H Q tid,
  (forall v, H ==> Q v) ->
  triple_ss H Q (pjoin (pval (vhandle tid))).
Proof.
  unfold triple_ss.
  intros H Q tid HHQ h Hh.
  apply (safe_ss_join ectx_hole tid).
  intros v.
  simpl.
  apply safe_ss_val.
  exact (HHQ v h Hh).
Qed. *)

(** Parallel composition: run e1 and e2 concurrently on disjoint heaps.
    Heap separation guarantees no data race between the two branches. *)
Lemma triple_ss_par : forall H1 H2 Q1 Q2 Q e1 e2,
  triple_ss H1 Q1 e1 ->
  triple_ss H2 Q2 e2 ->
  (forall v1 v2, (Q1 v1 \* Q2 v2) ==> Q (vpair v1 v2)) ->
  triple_ss (H1 \* H2) Q (ppar e1 e2).
Proof.
  unfold triple_ss.
  intros H1 H2 Q1 Q2 Q e1 e2 He1 He2 HQ h Hh.
  destruct Hh as (h1 & h2 & HH1 & HH2 & Hdisj & ->).
  eapply safe_ss_par.
  - exact Hdisj.
  - exact (He1 h1 HH1).
  - exact (He2 h2 HH2).
  - intros v1 v2 h1' h2' Hdisj' HQ1 HQ2.
    apply HQ.
    exists h1', h2'.
    exact (conj HQ1 (conj HQ2 (conj Hdisj' (eq_refl _)))).
Qed.


Lemma safe_ss_frame : forall h e Q h' R,
  safe_ss h e Q ->
  Fmap.disjoint h h' ->
  R h' ->
  safe_ss (Fmap.union h h') e (Q \*+ R).
Proof.
  cofix IH.
  intros h e Q h' R Hsafe Hdisj HR.
  destruct Hsafe as [h0 v Q0 HQ0
                    | h0 e0 Q0 Hnotval Hnotstuck Hsteps
                    | h01 h02 e01 e02 Q01 Q02 Q0 Hdisjoint Hs1 Hs2 Hcomb].
  - apply safe_ss_val.
    exists h0, h'.
    auto.
  - apply safe_ss_step.
    + exact Hnotval.
    + intros hf2 Hdisj2 Hstuck.
      rewrite Fmap.disjoint_union_eq_l in Hdisj2.
      destruct Hdisj2 as [Hdisj_h_hf2 Hdisj_h'_hf2].
      assert (Hdisj_h_h'hf2 : Fmap.disjoint h0 (Fmap.union h' hf2)).
      { rewrite Fmap.disjoint_union_eq_r. split.
        - exact Hdisj.
        - exact (Fmap.disjoint_sym Hdisj_h_hf2). }
      apply (Hnotstuck _ Hdisj_h_h'hf2).
      rewrite <- Fmap.union_assoc.
      exact Hstuck.
    + intros hf2 h'' e'' Hdisj2 Hstep.
      rewrite Fmap.disjoint_union_eq_l in Hdisj2.
      destruct Hdisj2 as [Hdisj_h_hf2 Hdisj_h'_hf2].
      assert (Hdisj_h_h'hf2 : Fmap.disjoint h0 (Fmap.union h' hf2)).
      { rewrite Fmap.disjoint_union_eq_r. split.
         - exact Hdisj.
         - exact (Fmap.disjoint_sym Hdisj_h_hf2). }
      rewrite -> Fmap.union_assoc in Hstep.
      destruct (Hsteps _ _ _ Hdisj_h_h'hf2 Hstep) as (h2' & Hdisj2' & Heqh'' & Hsafe2').
      rewrite Fmap.disjoint_union_eq_r in Hdisj2'.
      destruct Hdisj2' as [Hdisj_h2'_h' Hdisj_h2'_hf2].
      exists (Fmap.union h2' h').
      split.
      * rewrite Fmap.disjoint_union_eq_l.
        split.
        ++ exact (Fmap.disjoint_sym Hdisj_h2'_hf2).
        ++ exact Hdisj_h'_hf2.
      * split.
        ++ rewrite Fmap.union_assoc.
          exact Heqh''.
        ++ apply IH; assumption.
  - (* par: h = h01 ∪ h02.
       Strategy: keep h01 as left branch unchanged, absorb frame h' into right branch.
       IH (guarded: Hs2 is a subterm of safe_ss_par) gives safe_ss (h02 ∪ h') e02 (Q02 \*+ R).
       Then safe_ss_par reassembles the result. *)
    rewrite Fmap.disjoint_union_eq_l in Hdisj.
    destruct Hdisj as [Hdisj_h1_h' Hdisj_h2_h'].
    assert (Hdisj12h' : Fmap.disjoint h01 (Fmap.union h02 h')).
    { rewrite Fmap.disjoint_union_eq_r. split.
      - exact Hdisjoint.
      - exact (Fmap.disjoint_sym Hdisj_h1_h'). }
    rewrite Fmap.union_assoc.
    eapply safe_ss_par.
    + exact Hdisj12h'.
    + exact Hs1.
    + apply IH.
      * exact Hs2.
      * exact (Fmap.disjoint_sym Hdisj_h2_h').
      * exact HR.
    + intros v1 v2 h1' h2h'' Hdisj' HQ1 HQ2.
      destruct HQ2 as (h2' & hR & HQ2' & HR' & Hdisj2'R & Heq2h'').
      subst h2h''.
      rewrite Fmap.disjoint_union_eq_r in Hdisj'.
      destruct Hdisj' as [Hdisj_h1'_h2' Hdisj_h1'_hR].
      exists (Fmap.union h1' h2'), hR.
      split.
      * exact (Hcomb v1 v2 h1' h2' Hdisj_h1'_h2' HQ1 HQ2').
      * split; [exact HR' | split].
        -- rewrite Fmap.disjoint_union_eq_l.
           split.
           ++ exact (Fmap.disjoint_sym Hdisj_h1'_hR).
           ++ exact (Fmap.disjoint_sym Hdisj2'R).
        -- rewrite Fmap.union_assoc. reflexivity.
Qed.


(** Frame rule: if e is safe with H, then e is also safe with H \* H_frame,
    and the frame H_frame is preserved. *)
Lemma triple_ss_frame : forall H Q H_frame e,
  triple_ss H Q e ->
  triple_ss (H \* H_frame) (Q \*+ H_frame) e.
Proof.
 unfold triple_ss. intros H Q H_frame e Htriple h Hh.
  destruct Hh as (h1 & h2 & HH1 & HHf & Hdisj & ->).
  apply safe_ss_frame.
  - exact (Htriple h1 HH1).
  - exact Hdisj.
  - exact HHf.
Qed.





(** Helper: safe_ss implies not-stuck under any disjoint frame.
    Proved by induction on the expression (which is finite/inductive),
    inverting the coinductive safe_ss one level at each node. *)
Lemma safe_ss_not_stuck : forall h e Q hf,
  safe_ss h e Q ->
  Fmap.disjoint h hf ->
  ~ thread_stuck (Fmap.union h hf) e.
Proof.
  fix Hrec 2.
  intros h e Q hf Hs Hdisj Hstuck.
  destruct e;
    destruct Hs as [h0 v0 Q0 HQ | h0 e0 Q0 Hnotval Hnotstuck Hstep
                   | h01 h02 e01 e02 Q01 Q02 Q0 Hdisj12 Hs1 Hs2 Hcomb];
    try exact (stuck_val_inv Hstuck);
    try exact (Hnotstuck hf Hdisj Hstuck);
    try discriminate.
  (* ppar e1 e2 with safe_ss_par. After destruct Hs, e01=e1 e02=e2 (subst'd).
     Hs1 : safe_ss h01 e1 Q01, Hs2 : safe_ss h02 e2 Q02. *)
    rewrite Fmap.disjoint_union_eq_l in Hdisj.
  destruct Hdisj as [Hdisj1 Hdisj2].
  inversion Hstuck; subst; destruct E; simpl in *; try discriminate.
  all: try match goal with H : ppar _ _ = ppar ?a ?b |- _ =>
         injection H as Ha Hb; subst a b end.

  (* After subst, Hs1 : safe_ss h01 (fill E ...) Q01 or Hs2 : safe_ss h02 (fill E ...) Q02.
     Apply Hrec to whichever branch is stuck. *)
  - apply (Hrec h01 _ Q01 (Fmap.union h02 hf) Hs1).
    + rewrite Fmap.disjoint_union_eq_r. split.
      * exact Hdisj12.
      * exact (Fmap.disjoint_sym Hdisj1).
    + eapply stuck_deref_write.
      * rewrite <- Fmap.union_assoc.
        exact H0.
      * rewrite <- Fmap.union_assoc.
        exact H2.
  - apply (Hrec h02 _ Q02 (Fmap.union h01 hf) Hs2).
    + rewrite Fmap.disjoint_union_eq_r. split.
      * apply Fmap.disjoint_sym. exact Hdisj12.
      * apply Fmap.disjoint_sym. exact Hdisj2.
    + eapply stuck_deref_write. 
      * rewrite <- Fmap.union_assoc.
        rewrite Fmap.union_comm_of_disjoint with (h1 := h02) (h2 := h01).
        apply H0.
        exact (Fmap.disjoint_sym Hdisj12).
      * rewrite <- Fmap.union_assoc.
        rewrite Fmap.union_comm_of_disjoint with (h1 := h02) (h2 := h01).
        apply H2.
        exact (Fmap.disjoint_sym Hdisj12).
  - apply (Hrec h01 _ Q01 (Fmap.union h02 hf) Hs1).
    + rewrite Fmap.disjoint_union_eq_r. split.
      * exact Hdisj12.
      * exact (Fmap.disjoint_sym Hdisj1).
    + eapply stuck_assign_read.
      * rewrite <- Fmap.union_assoc.
        exact H0.
      * rewrite <- Fmap.union_assoc.
        exact H2.
  - apply (Hrec h02 _ Q02 (Fmap.union h01 hf) Hs2).
    + rewrite Fmap.disjoint_union_eq_r. split.
      * exact (Fmap.disjoint_sym Hdisj12).
      * exact (Fmap.disjoint_sym Hdisj2).
    + eapply stuck_assign_read.
      * rewrite <- Fmap.union_assoc.
        rewrite Fmap.union_comm_of_disjoint with (h1 := h02) (h2 := h01).
        apply H0.
        exact (Fmap.disjoint_sym Hdisj12).
      * rewrite <- Fmap.union_assoc.
        rewrite Fmap.union_comm_of_disjoint with (h1 := h02) (h2 := h01).
        apply H2.
        exact (Fmap.disjoint_sym Hdisj12).
  - apply (Hrec h01 _ Q01 (Fmap.union h02 hf) Hs1).
    + rewrite Fmap.disjoint_union_eq_r. split.
      * exact Hdisj12.
      * exact (Fmap.disjoint_sym Hdisj1).
    + eapply stuck_assign_write.
      * rewrite <- Fmap.union_assoc.
        exact H0.
      * rewrite <- Fmap.union_assoc.
        exact H2.
  - apply (Hrec h02 _ Q02 (Fmap.union h01 hf) Hs2).
    + rewrite Fmap.disjoint_union_eq_r. split.
      * apply Fmap.disjoint_sym. exact Hdisj12.
      * apply Fmap.disjoint_sym. exact Hdisj2.
    + eapply stuck_assign_write.
      * rewrite <- Fmap.union_assoc.
        rewrite Fmap.union_comm_of_disjoint with (h1 := h02) (h2 := h01).
        apply H0.
        exact (Fmap.disjoint_sym Hdisj12).
      * rewrite <- Fmap.union_assoc.
        rewrite Fmap.union_comm_of_disjoint with (h1 := h02) (h2 := h01).
        apply H2.
        exact (Fmap.disjoint_sym Hdisj12).

  - rewrite Fmap.disjoint_union_eq_l in Hdisj.
    destruct Hdisj as [Hdisj1 Hdisj2].
    inversion Hstuck; subst; simpl in *.

    (* after inversion Hstuck; subst *)
    repeat match goal with
    | H : fill ?E0 _ = ppar _ _ |- _ =>
        destruct E0; simpl in H; try discriminate;
        inversion H; subst; clear H
    end.

    + apply (Hrec h01 _ Q01 (Fmap.union h02 hf) Hs1).
      * rewrite Fmap.disjoint_union_eq_r. split.
        ++ exact Hdisj12.
        ++ exact (Fmap.disjoint_sym Hdisj1).
      * eapply stuck_deref_write.
        ++ rewrite <- Fmap.union_assoc.
          exact H0.
        ++ rewrite <- Fmap.union_assoc.
          exact H2.
    + apply (Hrec h02 _ Q02 (Fmap.union h01 hf) Hs2).
      * rewrite Fmap.disjoint_union_eq_r. split.
        ++ apply Fmap.disjoint_sym. exact Hdisj12.
        ++ apply Fmap.disjoint_sym. exact Hdisj2.
      * eapply stuck_deref_write. 
        ++ rewrite <- Fmap.union_assoc.
          rewrite Fmap.union_comm_of_disjoint with (h1 := h02) (h2 := h01).
          apply H0.
          exact (Fmap.disjoint_sym Hdisj12).
        ++ rewrite <- Fmap.union_assoc.
          rewrite Fmap.union_comm_of_disjoint with (h1 := h02) (h2 := h01).
          apply H2.
          exact (Fmap.disjoint_sym Hdisj12).
    + repeat match goal with
      | H : fill ?E1 _ = ppar _ _ |- _ =>
          destruct E1; simpl in H; try discriminate;
          inversion H; subst; clear H
      end.
      * apply (Hrec h01 _ Q01 (Fmap.union h02 hf) Hs1).
        -- rewrite Fmap.disjoint_union_eq_r. split.
          ++ exact Hdisj12.
          ++ exact (Fmap.disjoint_sym Hdisj1).
        -- eapply stuck_assign_read.
          ++ rewrite <- Fmap.union_assoc.
            exact H0.
          ++ rewrite <- Fmap.union_assoc.
             exact H2.
      * apply (Hrec h02 _ Q02 (Fmap.union h01 hf) Hs2).
        -- rewrite Fmap.disjoint_union_eq_r. split.
          ++ exact (Fmap.disjoint_sym Hdisj12).
          ++ exact (Fmap.disjoint_sym Hdisj2).
        -- eapply stuck_assign_read.
          ++ rewrite <- Fmap.union_assoc.
            rewrite Fmap.union_comm_of_disjoint with (h1 := h02) (h2 := h01).
            apply H0.
            exact (Fmap.disjoint_sym Hdisj12).
          ++ rewrite <- Fmap.union_assoc.
            rewrite Fmap.union_comm_of_disjoint with (h1 := h02) (h2 := h01).
            apply H2.
            exact (Fmap.disjoint_sym Hdisj12).
    + repeat match goal with
      | H : fill ?E1 _ = ppar _ _ |- _ =>
          destruct E1; simpl in H; try discriminate;
          inversion H; subst; clear H
      end.
      * apply (Hrec h01 _ Q01 (Fmap.union h02 hf) Hs1).
        -- rewrite Fmap.disjoint_union_eq_r. split.
          ++ exact Hdisj12.
          ++ exact (Fmap.disjoint_sym Hdisj1).
        -- eapply stuck_assign_write.
          ++ rewrite <- Fmap.union_assoc.
            exact H0.
          ++ rewrite <- Fmap.union_assoc.
             exact H2.
      * apply (Hrec h02 _ Q02 (Fmap.union h01 hf) Hs2).
        -- rewrite Fmap.disjoint_union_eq_r. split.
          ++ exact (Fmap.disjoint_sym Hdisj12).
          ++ exact (Fmap.disjoint_sym Hdisj2).
        -- eapply stuck_assign_write.
          ++ rewrite <- Fmap.union_assoc.
            rewrite Fmap.union_comm_of_disjoint with (h1 := h02) (h2 := h01).
            apply H0.
            exact (Fmap.disjoint_sym Hdisj12).
          ++ rewrite <- Fmap.union_assoc.
            rewrite Fmap.union_comm_of_disjoint with (h1 := h02) (h2 := h01).
            apply H2.
            exact (Fmap.disjoint_sym Hdisj12).
  - 

Admitted.

(** Tactic: peel fill/ectx layers and solve the stuck branch. *)
Ltac peel_and_solve :=
  (* peel any remaining fill E ... = ppar ... hypotheses *)
  repeat match goal with
  | H : fill ?E0 _ = ppar _ _ |- _ =>
      destruct E0; simpl in H; try discriminate;
      inversion H; subst; clear H
  end;
  (* solve the leaf: apply Hrec to left or right branch, using eassumption
     to find disjointness hypotheses regardless of their names *)
  match goal with
  | [ Hrec : forall h e Q hf0, safe_ss h e Q -> _ -> _,
      Hs : safe_ss ?h0 _ ?Q0,
      Hdisj12 : Fmap.disjoint ?h01 ?h02 |- _ ] =>
    first [
      (* left branch: Hrec on h01 with frame (h02 ∪ hf) *)
      apply (Hrec h01 _ Q0 (Fmap.union h02 _) Hs);
      [ rewrite Fmap.disjoint_union_eq_r; split;
        [ exact Hdisj12 | apply Fmap.disjoint_sym; eassumption ]
      | solve [
          eapply stuck_deref_write; rewrite <- Fmap.union_assoc; eassumption
        | eapply stuck_assign_read; rewrite <- Fmap.union_assoc; eassumption
        | eapply stuck_assign_write; rewrite <- Fmap.union_assoc; eassumption ] ]
    |
      (* right branch: Hrec on h02 with frame (h01 ∪ hf) *)
      apply (Hrec h02 _ Q0 (Fmap.union h01 _) Hs);
      [ rewrite Fmap.disjoint_union_eq_r; split;
        [ exact (Fmap.disjoint_sym Hdisj12) | apply Fmap.disjoint_sym; eassumption ]
      | solve [
          eapply stuck_deref_write; rewrite <- Fmap.union_assoc;
            rewrite Fmap.union_comm_of_disjoint with (h1 := h02) (h2 := h01);
            [ eassumption | exact (Fmap.disjoint_sym Hdisj12) ]
        | eapply stuck_assign_read; rewrite <- Fmap.union_assoc;
            rewrite Fmap.union_comm_of_disjoint with (h1 := h02) (h2 := h01);
            [ eassumption | exact (Fmap.disjoint_sym Hdisj12) ]
        | eapply stuck_assign_write; rewrite <- Fmap.union_assoc;
            rewrite Fmap.union_comm_of_disjoint with (h1 := h02) (h2 := h01);
            [ eassumption | exact (Fmap.disjoint_sym Hdisj12) ] ] ]
    ]
  end.

(** Tactic: solve a ppar stuck case end-to-end.
    Structure: split Hdisj, invert Hstuck, peel fill/ectx, solve branches. *)
Ltac solve_par_stuck :=
  (* split disjointness if not already split *)
  try match goal with
  | [ Hd : Fmap.disjoint (Fmap.union _ _) _ |- _ ] =>
      rewrite Fmap.disjoint_union_eq_l in Hd;
      destruct Hd as [?Hdisj1 ?Hdisj2]
  end;
  (* invert thread_stuck *)
  match goal with
  | [ Hs : thread_stuck _ (ppar _ _) |- _ ] =>
      inversion Hs; subst; simpl in *
  end;
  (* peel and solve all remaining subgoals *)
  peel_and_solve.

Lemma safe_ss_not_stuck : forall h e Q hf,
  safe_ss h e Q ->
  Fmap.disjoint h hf ->
  ~ thread_stuck (Fmap.union h hf) e.
Proof.
  fix Hrec 2.
  intros h e Q hf Hs Hdisj Hstuck.
  destruct e;
    destruct Hs as [h0 v0 Q0 HQ | h0 e0 Q0 Hnotval Hnotstuck Hstep
                   | h01 h02 e01 e02 Q01 Q02 Q0 Hdisj12 Hs1 Hs2 Hcomb];
    try exact (stuck_val_inv Hstuck);
    try exact (Hnotstuck hf Hdisj Hstuck);
    try discriminate.
  all : try solve_par_stuck.

Admitted.


Lemma safe_ss_step_preserve : forall e h Q hf h' e',
  safe_ss h e Q ->
  Fmap.disjoint h hf ->
  step (Fmap.union h hf) e h' e' ->
  exists h1', Fmap.disjoint h1' hf /\ h' = Fmap.union h1' hf /\ safe_ss h1' e' Q.
Proof.
  fix Hrec 1.
  intros e h Q hf h' e' Hsafe Hdisj Hstep.
  
  inversion Hsafe; subst.
  - inversion Hstep.
    destruct H0 as [e_inner [e_inner' [Hfill [He' Hhead]]]].
    destruct x; simpl in Hfill; try discriminate.
    simpl in Hfill.
    inversion Hfill; subst.
    inversion Hhead.
  - 
    


Admitted.



(** Bridge: safe_ss for a single thread implies pool_safe for a singleton pool. *)
Lemma safe_ss_to_pool_safe : forall h e Q,
  safe_ss h e Q ->
  pool_safe h (Fmap.single 0%nat (Running e)).
Proof.
  cofix IH. intros h e Q Hs.
  apply pool_safe_step.
  - (* not stuck *)
    unfold pool_stuck. intros (tid & e' & Hindom & Hread & Hstuck).
    rewrite Fmap.indom_single_eq in Hindom. subst.
    rewrite Fmap.read_single in Hread. injection Hread. intro. subst.
    eapply safe_ss_not_stuck.
    + exact Hs.
    + apply Fmap.disjoint_empty_r.
    + rewrite Fmap.union_empty_r. exact Hstuck.
  - (* successor *)
    intros h' tp' Hstep.
    inversion Hstep; subst.
    + (* pool_step_step *)
      rewrite Fmap.indom_single_eq in H. subst tid.
      rewrite Fmap.read_single in H0. injection H0. intro Hfill.
      rewrite Fmap.update_single.
      assert (Hstep_e : step (Fmap.union h Fmap.empty) e h' (fill E e_inner')).
      { exists E, e_inner, e_inner'. rewrite Fmap.union_empty_r. subst. auto. }
      destruct (safe_ss_step_preserve 
                  Hs (Fmap.disjoint_empty_r h) Hstep_e)
        as (h1' & _ & Heq & Hsafe').
      rewrite Fmap.union_empty_r in Heq. subst h'.
      eapply IH. exact Hsafe'.
    + (* pool_step_finish *)
      rewrite Fmap.indom_single_eq in H. subst tid.
      rewrite Fmap.read_single in H0. injection H0. intro. subst.
      rewrite Fmap.update_single.
      apply pool_safe_done.
      intros tid. rewrite Fmap.indom_single_eq. intro. subst.
      exists v. apply Fmap.read_single.
Qed.


(* Lemma safe_ss_to_pool_safe : forall h e Q,
  safe_ss h e Q ->
  pool_safe h (Fmap.single 0%nat (Running e)).
Proof.
  cofix IH.
  intros h e Q Hs.
  inversion Hs; subst.
  - apply pool_safe_step.
    + unfold pool_stuck. intros (tid & e' & Hindom & Hread & Hstuck).
      rewrite Fmap.indom_single_eq in Hindom. subst tid.
      rewrite Fmap.read_single in Hread. injection Hread. intro. subst e'.
      apply (stuck_val_inv Hstuck).
    +  (* forall pool_step → pool_safe *)
      intros h' tp' Hstep.
      inversion Hstep; subst.
      * (* pool_step_step: head_step h e_inner h' e_inner', with fill E e_inner = pval v *)
        rewrite Fmap.indom_single_eq in H0. subst tid.
        rewrite Fmap.read_single in H1. 
        injection H1. intro Hfill.
        (* Hfill : fill E e_inner = pval v *)
        symmetry in Hfill.
        apply fill_pval_inv in Hfill. 
        destruct Hfill as [-> Hei]. subst e_inner.
        (* e_inner = pval v: but head_step h (pval v) ... is impossible *)
        inversion H2. (* H2 : head_step h (pval v) h' e_inner' — no constructor matches *)
      * (* pool_step_finish: tp' = update (single 0 ...) 0 (Finished v0) *)
        rewrite Fmap.indom_single_eq in H0. subst tid.
        rewrite Fmap.read_single in H1. injection H1. intro. subst.
        rewrite Fmap.update_single.
        apply pool_safe_done.
        intros tid. rewrite Fmap.indom_single_eq. intro. subst.
        exists v0. apply Fmap.read_single.
  - apply pool_safe_step.
    + unfold pool_stuck. intros (tid & e' & Hindom & Hread & Hstuck).
      rewrite Fmap.indom_single_eq in Hindom. subst tid.
      rewrite Fmap.read_single in Hread. injection Hread. intro. subst e'.
      apply (H0 Fmap.empty).
      * apply Fmap.disjoint_empty_r.
      * rewrite Fmap.union_empty_r. 
        exact Hstuck.
    + intros h' tp' Hstep'.
      inversion Hstep'; subst.
      * (* pool_step_step *)
        rewrite Fmap.indom_single_eq in H2. subst tid.
        rewrite Fmap.read_single in H3. injection H3. intro Hfill. subst.
        (* now: head_step h e_inner h' e_inner', fill E e_inner = e *)
        assert (Hstep_expr : step (Fmap.union h Fmap.empty) (fill E e_inner) h' (fill E e_inner')).
        { exists E, e_inner, e_inner'. rewrite Fmap.union_empty_r. auto. }
        destruct (H1 Fmap.empty h' (fill E e_inner') (Fmap.disjoint_empty_r h) Hstep_expr)
          as (h1' & _ & Heq & Hsafe).
        rewrite Fmap.union_empty_r in Heq. subst h'.
        rewrite Fmap.update_single.
        eapply IH. exact Hsafe.
      * rewrite Fmap.indom_single_eq in H2. subst tid.
        rewrite Fmap.read_single in H3. injection H3. intro. subst.
        exfalso. exact (H v eq_refl).
  - apply pool_safe_step.
    + (* not stuck case for safe_ss_par: *)
      unfold pool_stuck. intros (tid & e' & Hindom & Hread & Hstuck).
      rewrite Fmap.indom_single_eq in Hindom. subst.
      rewrite Fmap.read_single in Hread. injection Hread. intro. subst.
      (* Hstuck : thread_stuck (h1 ∪ h2) (ppar e1 e2) *)
      eapply safe_ss_not_stuck.
      * eapply safe_ss_par; eauto.
      * apply Fmap.disjoint_empty_r.
      * rewrite Fmap.union_empty_r. exact Hstuck.
    + intros h' tp' Hstep'.
      inversion Hstep'; subst.
      * rewrite Fmap.indom_single_eq in H3. subst tid.
        rewrite Fmap.read_single in H4. injection H4. intro Hfill. subst.
        rewrite Fmap.update_single.
Admitted. *)

(** Adequacy: pool_safe means no reachable state is stuck. *)
Theorem adequacy : forall h tp h' tp',
  pool_safe h tp ->
  pool_steps h tp h' tp' ->
  ~ pool_stuck h' tp'.
Proof.
  intros h tp h' tp' Hsafe Hsteps.
  induction Hsteps as [| h1 h2 h3 tp1 tp2 tp3 Hstep Hsteps' IH].
  - (* refl: pool_safe h tp → ¬ pool_stuck h tp *)
    destruct Hsafe as [h0 tp0 Hall | h0 tp0 Hnotstuck Hsucc].
    + unfold pool_stuck. intros (tid & e & Hindom & Hread & Hstuck).
      destruct (Hall tid Hindom) as [v Hv].
      rewrite Hv in Hread. discriminate.
    + exact Hnotstuck.
  - (* trans: pool_step h1 tp1 h2 tp2, then pool_steps h2 tp2 h3 tp3 *)
    apply IH.
    destruct Hsafe as [h1' tp1' Hall | h1' tp1' Hnotstuck Hsucc].
    + (* pool_safe_done + pool_step → contradiction *)
      exfalso. inversion Hstep; subst;
        destruct (Hall tid ltac:(assumption)) as [v0 Hv0];
        rewrite Hv0 in *; discriminate.
    + exact (Hsucc h2 tp2 Hstep).
Qed.

(** No-crash-no-race: thread_stuck IS the data race detector.
    If no thread is ever stuck, then no data race can manifest. *)
Corollary triple_ss_safe : forall H Q e h h' tp',
  triple_ss H Q e ->
  H h ->
  pool_steps h (Fmap.single 0%nat (Running e)) h' tp' ->
  ~ pool_stuck h' tp'.
Proof.
  intros H Q e h h' tp' Htriple HH Hsteps.
  eapply adequacy; eauto.
  apply safe_ss_to_pool_safe with (Q := Q).
  exact (Htriple h HH).
Qed.

(** * Types *)
Definition type := val -> Prop.
Implicit Types t: type.

(* bot <: err <: t <: ok <: any <: top *)
(* bot <: abort <: top *)

Definition tsingle v1 : type := fun v => v = v1.
Definition terr : type := tsingle verr.
Definition tabort : type := tsingle vabort.

Definition ttop : type := fun _ => True.
Definition tbot : type := fun _ => False.
Definition tintersect t1 t2 : type := fun v => t1 v /\ t2 v.
Definition tunion t1 t2 : type := fun v => t1 v \/ t2 v.
Definition tnot t : type := fun v => not (t v).

(* Definition tref : type := (fun v => exists l, v = vloc l). *)

Definition has_type (l:loc) (v:val) : hprop :=
  fun h => exists ls, Fmap.read h l = (v, ls).

Definition type_of_val (v:val) : type := 
  match v with
  | vunit => (fun valu => valu = vunit)
  | vint _ => (fun valu => exists q, valu = vint q)
  | vfun _ _=> (fun valu => exists q1 q2, (valu = vfun q1 q2))
  | vfix _ _ _=> (fun valu => exists q1 q2 q3, (valu = vfix q1 q2 q3))
  (* | _ => (fun _ => false) *)
  | vloc _ => (fun valu => exists q, (valu = vloc q))
  | vstr _ => (fun valu => exists q, (valu = vstr q))
  | vbool _ => (fun valu => exists q, (valu = vbool q))
  | vconstr0 _=>  (fun valu => exists q, (valu = vconstr0 q))
  | vconstr1 _ _=>  (fun valu => exists q1 q2, (valu = vconstr1 q1 q2))
  | vconstr2 _ _ _ =>  (fun valu => exists q1 q2 q3, (valu = vconstr2 q1 q2 q3))
  | verr => (fun valu => (tsingle valu = terr))
  (* | vhandle _ => (fun valu => exists q, (valu = vhandle q)) *) (* commented out: vhandle removed *)
  | vabort => (fun valu => (tsingle valu = tabort))
  end.

Definition tpure := heap -> Prop.

Definition equal_val (v1:val) (v2:val) : tpure := 
  fun _ => v1 = v2.

Definition has_ref_type (l:loc) (v:val) (ty:type): tpure :=
  fun h => Fmap.indom h l /\ (exists ls, Fmap.read h l = (v, ls)) /\ type_of_val v = ty.

Definition colon (v:val) (ty:type) : tpure := 
   match (v, ty) with
  | (vloc q, _) => has_ref_type q v ty 
  | _ => 
  fun _ => ty = type_of_val v
  end.

Definition pure_and (p1 p2:tpure) : tpure := 
   fun h => p1 h /\ p2 h.

Definition pure_or (p1 p2:tpure) : tpure := 
   fun h => p1 h \/ p2 h.

Lemma and_idem : forall A : Prop, (A /\ A) <-> A.
Proof.
  intros A.
  split.
  - (* (A /\ A) -> A *)
    intros H.
    destruct H as [HA _].
    exact HA.
  - (* A -> (A /\ A) *)
    intros HA.
    apply (conj HA HA).
Qed.

Lemma leibniz_equality : forall (X : Type) (x y: X),
 x = y -> forall P : X -> Prop, P x -> P y.
Proof.
  intros. 
  rewrite -> H in H0. 
  auto.
(* FILL IN HERE *) Admitted.

(* Lemma and_idem_equal : forall A : Prop, (A /\ A) = A.
Proof.
  intros.
  

Admitted. *)



Lemma has_ref_type_duplicable: forall  ty q h,
  colon (vloc q) ty h <-> pure_and (colon (vloc q) ty) (colon (vloc q) ty) h.
Proof.
  
  intros.
  
  unfold pure_and. symmetry. apply and_idem. 
  
  (* this is probably not true, unless pure conj is lifted to hprop? *)
Qed.


Definition separation_type (l:loc) (v:val) (ty:type) : hprop :=
  fun h => (h = (Fmap.single l (v, lst_read 0))) /\ type_of_val v = ty.







(* Definition or_tprop (tp1 tp2: tprop) : hprop := 
  fun h => tp1 h \/ tp2 h. *)
  
Definition hstar (H1 H2 : hprop) : hprop :=
  fun (h:heap) => exists h1 h2, H1 h1
                             /\ H2 h2
                             /\ Fmap.disjoint h1 h2
                             /\ h = h1 \u h2.

Definition tprop := hprop.

Definition t_heap_and_pure (H:hprop) (P:tpure) : tprop := 
    fun h => exists h1 h2, H h1
                             /\ P h2
                             /\ Fmap.disjoint h1 h2
                             /\ h = h1 \u h2.

(* Definition tprop_and (T1 T2: tprop) : tprop := 
    fun h => exists h1 h2 h3, T1 (h1 \* h3)
                             /\ T2 (h2 \* h3)
                             /\ Fmap.disjoint h1 h2
                             /\ h = h1 \u h2 \u h3. *)

Theorem not_exists_iff_forall_not :
      (forall (A : Type) (P : A -> Prop), ~ (exists x, P x) <-> (forall x, ~ P x)).
    Proof.
      intros A P. split.
      - intros H_nex x H_Px. apply H_nex. exists x. exact H_Px.
      - intros H_fnot H_ex. destruct H_ex as [x H_Px]. apply (H_fnot x). exact H_Px.
    Qed.


  

(* Axiom  disjointness : forall (h1 h2:heap), (h1 = Fmap.single l v) /\ (Fmap.read h2 l = v) /\ Fmap.disjoint h1 h2 = false. *)

Lemma hsingle_has_type_same_loc: forall l v ty h, 
  t_heap_and_pure
  (separation_type l v ty )
   (has_ref_type  l v ty ) h <-> False.
Proof.
  intros. 
  iff H.
  2: { false. }
  unfold t_heap_and_pure in H.
  destruct H as (h1 & h2 & Hsep & Href & Hdisj & Hunion).
  unfold separation_type in Hsep. destruct Hsep as (Hh1 & _).
  unfold has_ref_type in Href. destruct Href as (Hindom & _ & _).
  subst h1.
  assert (Fmap.indom (Fmap.single l (v, lst_read 0)) l) by apply Fmap.indom_single.
  eapply Fmap.disjoint_inv_not_indom_both; eauto.
Qed.







  
  (* Fmap.read h l = v. *)

(* Definition colon *)
  

(* x->ref(1) ==> x:ref(1) *)
Lemma weakening: forall l v ls,
  l~~>(v, ls) ==> has_type l v.
Proof.
  intros. unfold has_type.
  unfold himpl. intros.
  apply hsingle_inv in H. subst.
  exists ls. applys Fmap.read_single.
Qed.



Lemma hsingle_duplicable: forall l v,
  has_type l v = has_type l v \* has_type l v.
Proof.
  (* this is probably not true, unless pure conj is lifted to hprop? *)
Abort.

Lemma hstar_hsingle_emp: forall l v,
  has_type l v \* \[] = has_type l v.
Proof.
  intros. apply hstar_hempty_r.
Qed.

Definition tint : type := tunion terr (fun v => exists i, v = vint i).
Definition tbool : type := tunion terr (fun v => exists b, v = vbool b).

Definition tforall A (f:A -> type) : type := fun v =>
  forall x:A, (f x) v.
Definition texists A (f:A -> type) : type := fun v =>
  exists x:A, (f x) v.

Declare Scope typ_scope.
Open Scope typ_scope.
Bind Scope typ_scope with type.

Notation "'∃' x1 .. xn , H" :=
  (texists (fun x1 => .. (texists (fun xn => H)) ..))
  (at level 39, x1 binder, H at level 50, right associativity,
   format "'[' '∃' '/ '  x1  ..  xn , '/ '  H ']'") : typ_scope.

Notation "'∀' x1 .. xn , H" :=
  (tforall (fun x1 => .. (tforall (fun xn => H)) ..))
  (at level 39, x1 binder, H at level 50, right associativity,
   format "'[' '∀' '/ '  x1  ..  xn , '/ '  H ']'") : typ_scope.

(** The type of finite lists. can be coinductive to be infinite.
  non-inductive recursive types are ignored for now. *)
Inductive tlist : type -> val -> Prop :=
  | tlist_err : forall t,
    tlist t verr
  | tlist_nil : forall t,
    tlist t vnil
  | tlist_cons : forall vh vt t,
    t vh ->
    tlist t vt ->
    tlist t (vcons vh vt).

Definition tnil : type := tunion terr (fun v => v = vnil).
Definition tcons t1 t2 : type :=
  tunion terr (fun v => exists v1 v2, v = vcons v1 v2 /\ t1 v1 /\ t2 v2).


(* This nonconstructive definition is not useful *)
Definition tany_nonconstructive : type := tnot tabort.
Definition tany : type :=
  ∀ t t1 t2,
    tunion tint (tunion tbool (tunion (tlist t) (tunion (tcons t1 t2) tnil))).

(** Unary logical relation on expressions *)
Notation E t := (fun e =>
  forall r, bigstep_pure e r -> t r).

Notation E_heap t := (fun e =>
  forall h1 h2 r, bigstep h1 e h2 r -> t r).

Notation is_fn vf :=
  (exists xf x e, vf = vfun x e \/ vf = vfix xf x e).

Definition tarrow t1 t2 : type := fun vf =>
  is_fn vf ->
  forall v, t1 v ->
  E t2 (papp (pval vf) (pval v)).

(** Dependent arrow *)
Definition tdarrow v t1 t2 : type := fun vf =>
  is_fn vf ->
  t1 v ->
  E t2 (papp (pval vf) (pval v)).

(** All values are of type top *)
Lemma ttop_intro: forall v,
  ttop v.
Proof.
  unfold ttop. jauto.
Qed.

Lemma tbot_inv: forall v,
  not (tbot v).
Proof.
  jauto.
Qed.

Lemma terr_intro:
  terr verr.
Proof.
  unfold terr, tsingle.
  reflexivity.
Qed.

Lemma tsingle_inv: forall v1 v2,
  tsingle v1 v2 -> v1 = v2.
Proof.
  unfold tsingle. intros.
  congruence.
Qed.

Lemma tsingle_intro: forall v,
  tsingle v v.
Proof.
  unfold tsingle.
  congruence.
Qed.

Lemma tabort_intro:
  tabort vabort.
Proof.
  unfold tabort.
  apply tsingle_intro.
Qed.

Lemma tint_intro: forall n,
  tint (vint n).
Proof.
  unfold tint.
  right.
  jauto.
Qed.

Lemma tcons_intro: forall t1 t2 v1 v2,
  t1 v1 ->
  t2 v2 ->
  (tcons t1 t2) (vcons v1 v2).
Proof.
  intros. unfold tcons.
  right. intros.
  exists v1 v2.
  splits*.
Qed.

(** * Subtyping *)
Definition subtype t1 t2 := forall v, t1 v -> t2 v.
Notation "t1 '<:' t2" := (subtype t1 t2) (at level 40).

Instance subtype_refl : Reflexive subtype.
Proof. unfold Reflexive, subtype. intros. auto. Qed.

Instance subtype_trans : Transitive subtype.
Proof. unfold Transitive, subtype. intros. auto. Qed.

Instance subtype_preorder : PreOrder subtype.
Proof. constructor. apply subtype_refl. apply subtype_trans. Qed.

Definition equiv t1 t2 := forall v, t1 v <-> t2 v.

Instance equiv_refl : Reflexive equiv.
Proof. unfold Reflexive, equiv. jauto. Qed.

Instance equiv_trans : Transitive equiv.
Proof. unfold Transitive, equiv. intros. split; rewrite H, H0; jauto. Qed.

Instance equiv_sym : Symmetric equiv.
Proof. unfold Symmetric, equiv. intros. split; rewrite H; jauto. Qed.

Instance equiv_equiv : Equivalence equiv.
Proof. constructor. apply equiv_refl. apply equiv_sym. apply equiv_trans. Qed.

(** * Properties of subtyping *)
Lemma function_variance: forall t1 t2 t3 t4,
  t3 <: t1 ->
  t2 <: t4 ->
  tarrow t1 t2 <: tarrow t3 t4.
Proof.
  unfold subtype, tarrow. intros.
  specializes H H3.
  specializes H1 H2 H.
Qed.

(** The standard subsumption rule is a consequence of the semantic definition. *)
Lemma subsumption: forall t1 t2 v,
  t1 v -> t1 <: t2 -> t2 v.
Proof.
  unfold subtype. intros.
  eauto.
Qed.

Lemma subtype_bot: forall t,
  tbot <: t.
Proof.
  unfold tbot, subtype. intros. false.
Qed.

Lemma subtype_top: forall t,
  t <: ttop.
Proof.
  unfold ttop, subtype. constructor.
Qed.

Lemma subtype_terr_tany:
  terr <: tany.
Proof.
  unfold terr, tany, subtype. intros.
  unfold tforall. intros.
  unfold tunion. left.
  unfold tint. left.
  assumption.
Qed.

Lemma subtype_terr_tlist: forall t,
  terr <: tlist t.
Proof.
  unfold terr, subtype. intros.
  apply tsingle_inv in H. subst v.
  apply tlist_err.
Qed.

(** top is the annihilator of union *)
Lemma tunion_ttop: forall t,
  equiv (tunion ttop t) ttop.
Proof.
  intros. iff H.
  { unfold ttop. eauto. }
  { unfold tunion, ttop. eauto. }
Qed.

Lemma tintersect_tbot: forall t,
  equiv (tintersect tbot t) tbot.
Proof.
  unfold tbot, tintersect. intros. iff H.
  { destr H. false. }
  { false. }
Qed.

Module Examples.

(* BEGIN ID *)
Definition id := vfun "x" (pvar "x").
Definition id_type1 : type := ∀ t, tarrow t t.
Definition id_type2 : type := ∀ v, tdarrow v ttop (tsingle v).

Lemma id_has_type1 : id_type1 id.
Proof.
  unfold id, id_type1.
  unfold tforall. intros.
  unfold tarrow. intros.
  inverts H1 as H1.
  { injects H1.
    inverts H5 as H5.
    assumption. (* this is the key step *) }
  { inverts H1 as H1. }
Qed.

Lemma id_has_type2 : id_type2 id.
Proof.
  unfold id, id_type2.
  unfold tforall. intros.
  unfold tdarrow. intros.
  unfold tsingle. intros.
  (* injects H. *)
  inverts H1 as H1.
  - injects H1.
    inverts H5 as H5.
    reflexivity. (* note the difference! *)
  - inverts H1 as H1.
Qed.
(* END ID *)

End Examples.

(** * Variance and mutability *)

(** These two disjuncts are included in the infinite set of disjuncts of the supertypes of t1 *)
Lemma contra_disjuncts: forall t1 v,
  (tunion ttop t1) v -> (exists t2, t1 <: t2 /\ t2 v).
Proof.
  unfold tunion, ttop, subtype.
  intros.
  destruct H.
  - exists ttop. jauto.
  - exists t1. jauto.
Qed.

Lemma contra_is_top: forall t1 v,
  ttop v <-> (exists t2, t1 <: t2 /\ t2 v).
Proof.
  iff H.
  { exists ttop. hint subtype_top. jauto. }
  { destr H. apply ttop_intro. }
Qed.

Definition tcov : type -> type := fun t1 v =>
  exists t2, t2 <: t1 -> t2 v.
Definition tcontra : type -> type := fun t1 v =>
  forall t2, t1 <: t2 -> t2 v.
Definition tinv : type -> type := fun t1 v => t1 v.
Definition twild : type := ttop.

Example ex_list: (tlist tint) (vcons (vint 1) (vcons (vint 2) vnil)).
Proof.
  apply tlist_cons.
  unfold tint.
  unfold tunion. right.
  eexists. reflexivity.
  apply tlist_cons.
  unfold tint.
  unfold tunion. right.
  eexists. reflexivity.
  apply tlist_nil.
Qed.

Lemma subtype_cov: forall t,
  t <: tcov t.
Proof.
  unfold subtype, tcov. intros.
  eauto.
Qed.

(* Lemma list_covariant: forall t,
  tlist t <: tlist (tcov t).
Proof.
  unfold subtype. intros.
  induction H.
  - apply tlist_nil.
  - apply tlist_cons.
    { unfold tcov. intros. exists t. auto. }
    { assumption. }
Qed. *)

(* Lemma list_contravariant: forall t,
  tlist (tcontra t) <: tlist t.
Proof.
  unfold subtype. intros.
  remember (tcontra t) as t1 eqn:H1.
  induction H.
  - apply tlist_nil.
  - apply tlist_cons.
    { subst. unfold tcontra in H.
      specializes* IHtlist.
      apply H.
      unfold subtype.
      auto. }
    { subst.
      specializes* IHtlist. }
Qed. *)

(** * Program specifications *)

(* Even though we use hprop, for pure logic we can just wrap everything in \[P] *)
Definition postcond := val -> hprop.

Implicit Types P: Prop.
Implicit Types H: hprop.
Implicit Types Q: postcond.

Inductive spec :=
  | req : hprop -> spec -> spec
  | ens : postcond -> spec
  | sexists : forall A, (A -> spec) -> spec
  | sforall : forall A, (A -> spec) -> spec
  | sintersect : spec -> spec -> spec.

Implicit Types s: spec.

Declare Scope spec_scope.
Open Scope spec_scope.
Bind Scope spec_scope with spec.

Notation "'∃' x1 .. xn , H" :=
  (texists (fun x1 => .. (texists (fun xn => H)) ..))
  (at level 39, x1 binder, H at level 50, right associativity,
   format "'[' '∃' '/ '  x1  ..  xn , '/ '  H ']'") : spec_scope.

Notation "'∀' x1 .. xn , H" :=
  (tforall (fun x1 => .. (tforall (fun xn => H)) ..))
  (at level 39, x1 binder, H at level 50, right associativity,
   format "'[' '∀' '/ '  x1  ..  xn , '/ '  H ']'") : spec_scope.

Inductive spec_satisfies : heap -> heap -> val -> spec -> Prop :=

  | s_req : forall h1 h2 r s H,
    (forall hp hr,
      H hp ->
      h1 = Fmap.union hr hp ->
      Fmap.disjoint hr hp ->
      spec_satisfies hr h2 r s) ->
    spec_satisfies h1 h2 r (req H s)

  | s_ens : forall Q h1 h2 h3 r,
    Q r h3 ->
    h2 = Fmap.union h1 h3 ->
    Fmap.disjoint h1 h3 ->
    spec_satisfies h1 h2 r (ens Q)

  | s_ex : forall h1 h2 r (A:Type) (f:A->spec),
    (exists (b:A), spec_satisfies h1 h2 r (f b)) ->
    spec_satisfies h1 h2 r (@sexists A f)

  | s_all : forall h1 h2 r (A:Type) (f:A->spec),
    (forall (b:A), spec_satisfies h1 h2 r (f b)) ->
    spec_satisfies h1 h2 r (@sforall A f)

  | s_intersect : forall h1 h2 r s1 s2,
    spec_satisfies h1 h2 r s1 ->
    spec_satisfies h1 h2 r s2 ->
    spec_satisfies h1 h2 r (sintersect s1 s2)
  .

Definition subsumes s1 s2 := forall h1 h2 r,
  spec_satisfies h1 h2 r s1 ->
  spec_satisfies h1 h2 r s2.

Definition ens_ H := ens (fun r => \[r = vunit] \* H).
Definition empty := ens_ \[True].
Notation req_ H := (req H empty).

(*
  case v of
  | p1 => s1
  | p2 => s2

  is written as

  intersect
    (req (p1 v) (ens s1))
    (req (p2 v /\ not (p1 v)) (ens s2))
*)

Fixpoint scase_ P v (cases:list ((val -> Prop) * spec)) : spec :=
  match cases with
  | nil => empty
  | (p, s) :: cs =>
    sintersect (req \[p v /\ not P] s) (scase_ (p v /\ P) v cs)
  end.

Definition scase v (cases:list ((val -> Prop) * spec)) : spec :=
  scase_ True v cases.

(** * Introduction/inversion lemmas, and other properties of specs *)
Lemma req_pure_intro : forall h1 h2 r P s,
  (P -> spec_satisfies h1 h2 r s) ->
  spec_satisfies h1 h2 r (req \[P] s).
Proof.
  intros.
  apply s_req. intros.
  hinv H0. subst. rew_fmap.
  apply* H.
Qed.

Lemma empty_intro: forall h,
  spec_satisfies h h vunit empty.
Proof.
  unfold empty. intros. eapply s_ens.
  hintro. splits*. hintro. all: auto.
Qed.

(** * Semantics of program specs *)
Definition program_has_spec (s:spec) (e:expr) :=
  forall h1 h2 r,
    bigstep h1 e h2 r ->
    spec_satisfies h1 h2 r s.

Lemma program_has_spec_assert: forall b,
  program_has_spec (req_ \[b = true])
   (passert (pval (vbool b))).
Proof.
  intros.
  unfold program_has_spec. introv Hb.
  inverts Hb as Hb.
  apply req_pure_intro. intros.
  apply empty_intro.
Qed.

(** * Semantics of triples *)
Definition triple (H:tprop) Q e :=
  forall h1, H h1 ->
  forall h2 r, bigstep h1 e h2 r -> Q r h2.

Definition pure_triple P (Q:val->Prop) e :=
  P -> forall r, bigstep_pure e r -> Q r.

Definition pure_triple_heap P (Q:val->Prop) e :=
  P -> forall r, bigstep empty_heap e empty_heap r -> Q r.

(** * Relation to pure triples *)
Definition triple_to_pure_triple : forall P (Q:val->Prop) e,
  triple \[P] (fun r => \[Q r]) e ->
  pure_triple_heap P Q e.
Proof.
  unfold pure_triple_heap, triple. intros.
  specializes H empty_heap.
  forward H. hintro. assumption.
  specializes H H1.
  hinv H.
  assumption.
Qed.

Definition pure_triple_to_triple : forall P (Q:val->Prop) e,
  pure_triple_heap P Q e ->
  triple \[P] (fun r => \[Q r]) e.
Proof.
  unfold pure_triple_heap, triple. intros.
  hinv H0. subst h1.
  specializes H H0 r.
  (* for arbitrary e, we cannot ensure that the heap after execution is empty. pure triples only describe programs which don't use heap operations. *)
Abort.

(** * Structural rules *)
(** Triple subsumption, or the rule of consequence *)
Lemma triple_conseq: forall H1 H2 Q1 Q2 e,
  triple H1 Q1 e ->
  H2 ==> H1 ->
  Q1 ===> Q2 ->
  triple H2 Q2 e.
Proof.
  unfold triple. intros.
  specializes H0 H4.
  specializes H H0 H5.
  specializes~ H3 H.
Qed.

(** This rule is only true in Hoare logic. In separation logic it requires frame inference, which the semantic [==>] does not do. *)
Lemma stronger_triple_subsumption: forall P1 P2 (Q1 Q2:val->Prop) e,
  pure_triple P2 Q2 e ->
  (P1 -> P2) ->
  (forall r, Q2 r /\ P1 -> Q1 r) ->
  pure_triple P1 Q1 e.
Proof.
  unfold pure_triple. intros.
  specializes H0 H2.
  specializes H H0 H3.
Qed.

Lemma triple_extract_pure_r: forall H P Q e,
  (P -> triple H Q e) ->
  triple (H \* \[P]) Q e.
Proof.
  unfold triple. intros.
  hinv H1. hinv H3. subst. rew_fmap *.
Qed.

(** * Triples for program constructs *)
Lemma triple_val: forall H v,
  triple H (fun r => H \* \[r = v])
   (pval v).
Proof.
  unfold triple. intros.
  hintro.
  inverts H1 as H1.
  splits*.
Qed.

Ltac def_rewrite H := match type of H with | ?a = ?b => change a with b end.

Axiom hstar_hpure_ll : forall P H h,
  (H \* \[P]) h = (P /\ H h).

Lemma triple_val2: forall H v ty,
  triple (H \* \[type_of_val v = ty]) 
  (fun r => H \* \[type_of_val v = ty /\ r = v /\type_of_val r = ty])
   (pval v).
Proof.
  unfold triple. intros.
  hintro.
  inverts H1 as H1.
  rewrite -> hstar_hpure_ll in H0.
  splits*.
Qed.



Lemma triple_err: forall H v,
  triple H (fun r => H \* \[r = verr])
   (pval verr).
Proof.
  intros. applys triple_val verr.
Qed.

Lemma triple_abort: forall H v,
  triple H (fun r => H \* \[r = vabort])
   (pval vabort).
Proof.
  intros. applys triple_val vabort.
Qed.

(** Why is the statement of this rule this way?

  In the value case, the use of Q1 in the precondition allows us to know what value e1 returns.

  In the abort case, we don't have a triple, but still need a way to assume what e1 returns - hence the use of an entailment, to put the assumption back in positive position.

  Suppose we used an equality with Q2. As the equality is in negative position, we would then have to prove the equality, without knowledge of what e1 returns. *)
Lemma triple_plet: forall H Q1 Q2 x e1 e2,
  triple H Q1 e1 ->
  (forall v,
    v <> vabort ->
    triple (Q1 v) Q2 (subst x v e2)) ->
  (forall v,
    v = vabort ->
    (fun r => Q1 v \* \[r = vabort]) ===> Q2) ->
  triple H Q2 (plet x e1 e2).
Proof.
  unfold triple. intros.
  inverts H4 as H4.
  { specializes H0 H3 H4. }
  { clear H1.
    specializes H0 H3 H4.
    specializes H2 vabort.
    forward H2 by reflexivity.
    apply H2.
    hintro.
    splits*. }
Qed.

Lemma triple_pif_true: forall H Q e1 e2,
  triple H Q e1 ->
  triple H Q (pif (pval (vbool true)) e1 e2).
Proof.
  unfold triple. intros.
  inverts H2 as H2.
  eauto.
Qed.

Lemma triple_pif_false: forall H Q e1 e2,
  triple H Q e2 ->
  triple H Q (pif (pval (vbool false)) e1 e2).
Proof.
  unfold triple. intros.
  inverts H2 as H2.
  eauto.
Qed.

(** This combined rule also works *)
Lemma triple_pif: forall H Q e1 e2 (b:bool),
  (b = true -> triple H Q e1) ->
  (b = false -> triple H Q e2) ->
  triple H Q (pif (pval (vbool b)) e1 e2).
Proof.
  unfold triple. intros.
  destruct b; intros.
  - inverts H3 as H3.
    specializes H0 H2 H3.
  - inverts H3 as H3.
    specializes H1 H2 H3.
Qed.

Lemma triple_ptypetest: forall H tag v,
  triple H (fun r => H \* \[r = vbool (interpret_tag tag v)])
    (ptypetest tag (pval v)).
Proof.
  unfold triple. intros.
  hintro.
  inverts H1 as H1.
  jauto.
Qed.

(** Use triples in the proof instead of unfolding everything *)
Lemma triple_ptypecast_success: forall H tag v,
  interpret_tag tag v = true ->
  triple H (fun r => H \* \[r = v])
    (ptypecast tag v).
Proof.
  unfold ptypecast. intros.
  eapply triple_plet.
  { apply triple_ptypetest. }
  { intros.
    simpl.
    apply triple_extract_pure_r. intros. subst. rewrite H0.
    apply triple_pif_true.
    apply triple_val. }
  { intros. xsimpl. } (* vacuous; abort cannot happen as result is bool *)
Qed.

Lemma triple_ptypecast_failure: forall H tag v,
  interpret_tag tag v = false ->
  triple H (fun r => H \* \[r = vabort])
    (ptypecast tag v).
Proof.
  unfold ptypecast. intros.
  eapply triple_plet.
  { apply triple_ptypetest. }
  { intros. simpl.
    apply triple_extract_pure_r. intros. subst. rewrite H0.
    apply triple_pif_false.
    apply triple_val. }
  { intros. xsimpl. }
Qed.

(* semantic reasoning also works *)
Lemma triple_ptypecast_failure1: forall H tag v,
  interpret_tag tag v = false ->
  triple H (fun r => H \* \[r = vabort])
    (ptypecast tag v).
Proof.
  unfold triple. intros.
  hintro.
  inverts H2 as H2.
  simpl in H10.
  inverts H10 as H10.
  { inverts H2 as H2.
    false. }
  { inverts H2 as H2.
    inverts H10 as H10.
    splits*. }
  { inverts H2 as H2. }
Qed.

Lemma triple_pmatch: forall v cases H Q,
  Forall (fun c => match c with | (tag, eb) =>
      triple (H \* \[interpret_tag tag v = true]) Q eb
    end) cases ->
  triple H Q (pmatch (pval v) cases).
Proof.
  intros.
  induction H0.
  { unfold triple. intros.
    inverts H1 as H1. }
  { destruct x as [tag eb]. clear H1.
    unfold triple. intros.
    inverts H2 as H2.
    { unfold triple in H0.
      eapply H0.
      - hintro. jauto.
      - assumption. }
    { unfold triple in IHForall.
      specializes IHForall H1 H10. } }
Qed.

(** * Pure triples *)
Lemma pure_triple_val: forall P v,
  pure_triple P (fun r => P /\ r = v)
   (pval v).
Proof.
  unfold pure_triple. intros.
  inverts H0 as H0.
  splits*.
Qed.

(** This also subsumes the Var2 rule, which says that variables can be renamed *)
Lemma type_triple_val: forall P t v,
  t v ->
  pure_triple P (fun r => P /\ t r)
   (pval v).
Proof.
  unfold pure_triple. intros.
  lets: pure_triple_val P H1.
  assumption.
  destruct H2. subst r.
  jauto.
Qed.

(** This does not require the typical [mod(e) ∩ free(P) = \emptyset]
  because of immutability. *)
Lemma type_triple_constancy: forall P P1 (Q1:val->Prop) e,
  pure_triple P1 Q1 e ->
  pure_triple (P1 /\ P) (fun r => P /\ Q1 r) e.
Proof.
  unfold pure_triple. intros.
  splits*.
Qed.

Lemma type_triple_conseq: forall P1 P2 (Q1 Q2:val->Prop) e,
  pure_triple P1 Q1 e ->
  (P2 -> P1) ->
  (forall v, Q1 v -> Q2 v) ->
  pure_triple P2 Q2 e.
Proof.
  unfold pure_triple. intros.
  jauto.
Qed.

Lemma type_triple_var1: forall P v,
  pure_triple P (fun r => P /\ tsingle v r) (pval v).
Proof.
  unfold pure_triple. intros.
  inverts H0 as H0.
  hint tsingle_intro.
  splits*.
Qed.

(** We do not annotate function values with specifications to avoid impredicativity, relying instead on there being a universally-quantified lemma in the context for us to instantiate. *)
Lemma type_triple_call: forall P (Q:val->Prop) vf v,
  is_fn vf ->
  (forall v, pure_triple P Q (papp (pval vf) (pval v))) ->
  pure_triple P (fun r => P /\ Q r) (papp (pval vf) (pval v)).
Proof.
  unfold pure_triple. intros.
  splits*.
Qed.

Lemma type_triple_pif: forall P (Q:val->Prop) e1 e2 (b:bool),
  (b = true -> pure_triple P Q e1) ->
  (b = false -> pure_triple P Q e2) ->
  pure_triple P Q (pif (pval (vbool b)) e1 e2).
Proof.
  unfold pure_triple. intros.
  destruct b; intros.
  - inverts H2 as H2.
    specializes H H1 H2.
  - inverts H2 as H2.
    specializes H0 H1 H2.
Qed.

Lemma type_triple_plet: forall P (Q1 Q2:val->Prop) x e1 e2,
  pure_triple P Q1 e1 ->
  (forall v, pure_triple (Q1 v) Q2 (subst x v e2)) ->
  pure_triple P Q2 (plet x e1 e2).
Proof.
  unfold pure_triple. intros.
  inverts H2 as H2.
  specializes H H1 H2.
Qed.

Lemma type_triple_ptypetest: forall P tag v,
  pure_triple P (fun r => P /\ r = vbool (interpret_tag tag v))
    (ptypetest tag (pval v)).
Proof.
  unfold pure_triple. intros.
  inverts H0 as H0.
  splits*.
Qed.

Lemma type_triple_cast: forall P v tag,
  pure_triple P
    (fun r =>
      (P /\ interpret_tag tag v = true) \/
      (P /\ interpret_tag tag v = false /\ tabort r))
    (ptypecast tag v).
Proof.
  unfold ptypecast. intros.
  eapply type_triple_plet.
  apply type_triple_ptypetest.
  simpl. intros.
  (* can't use if triple as that doesn't produce a disjunctive post-state.
    back to semantic reasoning. *)
  unfold pure_triple. intros.
  destruct (interpret_tag tag0 v).
  { left. jauto. }
  { destruct H. subst v0.
    inverts H0 as H0.
    inverts H0 as H0.
    hint tabort_intro.
    right. jauto. }
Qed.


(* It's also possible to prove this semantically *)
Lemma type_triple_cast_sem: forall P v tag,
  pure_triple P
    (fun r =>
      (P /\ interpret_tag tag v = true) \/
      (P /\ interpret_tag tag v = false /\ tabort r))
    (ptypecast tag v).
Proof.
  unfold pure_triple. intros.
  inverts H0 as H0.
  inverts H6 as H6.
  { inverts H0 as H0.
    left. jauto. }
  { inverts H0 as H0.
    right. inverts H6 as H6.
    hint tabort_intro.
    jauto. }
Qed.

Lemma type_triple_match: forall v cases P (Q:val->Prop),
  Forall (fun c => match c with | (tag, eb) =>
      pure_triple (P /\ interpret_tag tag v = true) Q eb
    end) cases ->
  pure_triple P Q (pmatch (pval v) cases).
Proof.
  intros.
  induction H.
  { unfold pure_triple. intros.
    inverts H0 as H0. }
  { destruct x as [tag eb].
    unfold pure_triple. intros.
    inverts H2 as H2.
    { unfold pure_triple in H.
      eapply H.
      - jauto.
      - assumption. }
    { unfold pure_triple in IHForall.
      specializes IHForall H1 H8. } }
Qed.

(** In this formalization, constructors are already in ANF, and we only model
  the types of nil and cons. We thus only prove this constructor case for the
  cons type/value. *)
Lemma type_triple_constr: forall P v1 v2 t1 t2,
  t1 v1 ->
  t2 v2 ->
  pure_triple P (fun r => P /\ tcons t1 t2 r) (pval (vcons v1 v2)).
Proof.
  unfold pure_triple. intros.
  inverts H2 as H2.
  hint tcons_intro.
  jauto.
Qed.

(** Lambdas are not annotated with specs to avoid impredicativity.
  The strongest thing we can prove is that they have a singleton type. *)
Lemma type_triple_lambda: forall P x e,
  pure_triple P (fun r => P /\ tsingle (vfun x e) r) (pval (vfun x e)).
Proof.
  intros.
  apply pure_triple_val.
Qed.

(** Arrow type in terms of Hoare triple *)
Definition tarrow_ t1 t2 : type := fun vf =>
  is_fn vf ->
  forall v,
    pure_triple (t1 v) (fun r => t2 r) (papp (pval vf) (pval v)).

Definition tarrow_heap_ t1 t2 : type := fun vf =>
  is_fn vf ->
  forall v,
    triple \[t1 v] (fun r => \[t2 r]) (papp (pval vf) (pval v)).

(** Type assertions talk about strictly fewer executions. *)
Lemma tarrow_triple: forall t1 t2,
  tarrow t1 t2 <: tarrow_ t1 t2.
Proof.
  unfold tarrow, tarrow_. unfold subtype, pure_triple.
  intros.
  specializes H H0 H1.
Qed.

(** This would not be provable if we had heaps in the big-step semantics, but since we don't, it's fine. *)
Lemma tarrow_triple_conv: forall t1 t2,
  tarrow_ t1 t2 <: tarrow t1 t2.
Proof.
  unfold tarrow, tarrow_. unfold subtype, pure_triple.
  intros.
  specializes H H0 H1 r.
Qed.

(* BEGIN TAIL *)
Definition tail := vfun "x"
  (pmatch (pvar "x") (
    (tag_nil, pval verr) ::
    (tag_cons, (plet "y" (psnd (pvar "x")) (pvar "y"))) ::
    nil)).

(* sanity check for big-step semantics, pmatch, ANF *)
Example ex_tail: exists r,
  bigstep empty_heap (papp (pval tail) (pval (vcons (vint 1) vnil))) empty_heap r /\ r = vnil.
Proof.
  unfold tail. simpl. eexists.
  split.
  { eapply eval_app_fun. reflexivity.
    simpl.
    eapply eval_pmatch_skip. simpl. reflexivity.
    eapply eval_pmatch. simpl. reflexivity.
    eapply eval_plet.
    apply eval_psnd2.
    simpl.
    unfold vnil, not. intros. inverts H as H.
    apply eval_pval. }
  { reflexivity. }
Qed.

Definition tail_sp1 := ∀ t, tarrow (tlist t) (tlist t).
Definition tail_sp2 := ∀ t, tarrow (tlist t) (tunion (tlist t) tabort).
Definition tail_sp3 := ∀ t, tarrow (tcons t (tlist t)) (tlist t).
Definition tail_sp4 := ∀ t,
  tintersect
    (tarrow (tnot (tcons t (tlist t))) tabort)
    (tarrow (tcons t (tlist t)) (tlist t)).

(* case is encoded manually. too much of a pain to do it with dependent arrows *)
Definition tail_sp5 := ∀ t,
  tintersect
    (tarrow (tcons t (tlist t)) (tlist t))
    (tarrow tnil terr).

Definition tail_sp6 := ∀ t (ys:type),
  tintersect
    (tarrow (tcons t ys) ys)
    (tarrow (tnot (tcons t ys)) terr).

Definition tail_sp7 := tarrow tany tany.

Lemma tail_sp1_sp7:
  tail_sp1 <: tail_sp7.
Proof.
  unfold subtype, tail_sp1, tail_sp7.
  intros.
  specializes H tany.
  unfold tarrow. intros. subst.
  unfold tarrow in H.
  specializes H H0.
  (* we now have to prove that given v0:Any, v0:List Any *)
Abort.

Lemma tail_sp6_sp7:
  tail_sp6 <: tail_sp7.
Proof.
  unfold subtype, tail_sp6, tail_sp7. intros.
  specializes H tany tany. destruct H.
  unfold tarrow. intros.
  destruct (classic (tcons tany tany v0)).
  - specializes H H1 H4.
  - specializes H0 H1 H3.
    applys~ subtype_terr_tany.
Qed.
(* Print Assumptions tail_sp6_sp7. *)

Lemma tail_sp6_sp1:
  tail_sp6 <: tail_sp1.
Proof.
  unfold subtype, tail_sp6, tail_sp1. intros.
  unfold tforall. intros t1.
  specializes H t1 (tlist t1). destruct H.
  unfold tarrow. intros.
  destruct (classic (tcons t1 (tlist t1) v0)).
  - specializes H H1 H4 H3.
  - specializes H0 H1 H4 H3.
    apply~ subtype_terr_tlist.
Qed.

Lemma tail_sp4_sp2:
  tail_sp4 <: tail_sp2.
Proof.
  unfold subtype, tail_sp4, tail_sp2. intros.
  unfold tforall. intros t1.
  specializes H t1. destruct H.
  unfold tarrow. intros.
  destruct (classic (tcons t1 (tlist t1) v0)).
  - specializes H0 H1 H4 H3.
    left.
    assumption.
  - specializes H H1 H4 H3.
    right.
    assumption.
Qed.

Lemma tail_sp4_sp3:
  tail_sp4 <: tail_sp3.
Proof.
  unfold subtype, tail_sp4, tail_sp3. intros.
  unfold tforall. intros t1.
  specializes H t1. destruct H.
  unfold tarrow. intros.
  destruct (classic (tcons t1 (tlist t1) v0)).
  - specializes H0 H1 H4 H3.
  - specializes H H1 H4 H3.
Qed.
(* END TAIL *)

(* BEGIN APPLY *)
Definition apply := vfun "f" (pfun "x" (papp (pvar "f") (pvar "x"))).
Definition apply_type1 := ∀ a b, tarrow (tarrow a b) (tarrow a b).
Definition apply_type2 := ∀ b x, tarrow (tarrow (tsingle x) b) (tdarrow x ttop b).
Definition apply_spec := forall (f x:val) (b:type),
  pure_triple (is_fn f /\ (tarrow (tsingle x) b) f)
    (fun r => b r)
      (plet "applyf" (papp (pval apply) (pval f))
       (papp (pvar "applyf") (pval x))).

Lemma apply_has_type1:
  apply_type1 apply.
Proof.
  unfold apply_type1, apply.
  unfold tforall. intros a b.

  (* assume v, the value eventually bound to f, has function type.
    then confirm using the big-step semantics. *)
  unfold tarrow at 1. intros.
  inverts H1 as H1. 2: { invert H1. } injects H1.
  inverts H5 as H5.
  clear H.

  (* do the same for v0/x *)
  unfold tarrow. intros.
  inverts H2 as H2. 2: { invert H2. } injects H2.
  clear H. simpl in H6.

  (* we know v is of function type, so we have to handle
    both cases when using the big-step semantics *)
  inverts H6 as H6.

  { unfold tarrow in H0.
    forward H0. exists "_". exs. left. reflexivity.
    specializes H0 H1.
    eapply H0.
    eapply pure_app_fun. reflexivity.
    eassumption. }

  { unfold tarrow in H0.
    forward H0. exs. right. reflexivity.
    specializes H0 H1.
    eapply H0.
    eapply pure_app_fix. reflexivity.
    eassumption. }
Qed.

Lemma apply_has_type2:
  apply_type2 apply.
Proof.
  unfold apply_type2, apply.
  unfold tforall. intros b x.

  (* assume v, the value eventually bound to f, has function type.
    then confirm using the big-step semantics. *)
  unfold tarrow at 1. intros.
  inverts H1 as H1. 2: { invert H1. } injects H1.
  inverts H5 as H5.
  clear H.

  (* do the same for v0/x *)
  unfold tdarrow. intros.
  inverts H2 as H2. 2: { invert H2. } injects H2.
  simpl in H6. clear H.

  (* we know v is of function type, so we have to handle
    both cases when using the big-step semantics *)
  inverts H6 as H6.

  { unfold tarrow, tsingle in H0.
    forward H0. exists "_". exs. left. reflexivity.
    specializes H0 x.
    forward H0 by reflexivity.
    specializes H0 r.
    apply H0.
    eapply pure_app_fun. reflexivity.
    eassumption. }

  { unfold tarrow, tsingle in H0.
    forward H0. exs. right. reflexivity.
    specializes H0 x.
    forward H0 by reflexivity.
    specializes H0 r.
    apply H0.
    eapply pure_app_fix. reflexivity.
    eassumption. }
Qed.

Lemma apply_has_spec:
  apply_spec.
Proof.
  unfold apply_spec, apply. unfold pure_triple. intros.
  destruct H.

  (* use the arrow type. given f is a function, and we supply the singleton, we know the result is of b *)
  unfold tarrow, tsingle in H1.
  specializes H1 H x. forward H1 by reflexivity.

  inverts H0 as H0.
  simpl in H7.
  (* H0 is the execution of e1, which applies apply to f.
    H9 is e2, which applies the result to x. *)

  inverts H0 as H0. 2: { inverts H0 as H0. } injects H0.
  simpl in H7.
  inverts H7 as H7.

  (* now we know that e1 returned a function.
    continue symbolically executing e2. *)
  2: { invert H5. }
  inverts H5 as H5.
  simpl in H7.
  eauto.
Qed.
(* END APPLY *)

(* BEGIN LENGTH *)
Definition length_list := vfix "length" "xs"
  (pmatch (pvar "xs")
    ((tag_nil, pval (vint 0)) ::
    (tag_cons,
      plet "tail" (psnd (pvar "xs"))
      (plet "r1" (papp (pvar "length") (pvar "tail"))
        (padd (pval (vint 1)) (pvar "r1")))) ::
    nil)).

Definition length_list_type := ∀ t, tarrow (tlist t) tint.

Lemma length_list_has_type:
  length_list_type length_list.
Proof.
  unfold length_list_type, length_list.
  unfold tforall. intros t.
  unfold tarrow. intros _ v Ht.
  (* induction on the structure of the type of the input list *)
  induction Ht; intros * Hb.
  { (* err base case *)
    inverts Hb as Hb. { inverts Hb as Hb. } injects Hb.
    simpl in H3.
    inverts H3 as H3. { false. }
    inverts H5 as H5. { false. }
    inverts H6 as H6. }
  { (* empty list base case *)
    inverts Hb as Hb. { inverts Hb as Hb. } injects Hb.
    simpl in H3.
    inverts H3 as H3. 2: { false. }
    inverts H5 as H5.
    apply tint_intro. }
  { (* inductive case *)
    inverts Hb as Hb. { inverts Hb as Hb. } injects Hb.
    simpl in H4.
    inverts H4 as H4. { false. }
    inverts H6 as H6. 2: { false. }
    clear H4 H6.
    inverts H7 as H7. simpl in H6.
    inverts H6 as H6.
    (* recursive call *)
    { (* if it doesn't abort *)
      clear H5.
      inverts H8 as H8.
      inverts H7 as H7.
      specializes IHHt H6.
      destruct IHHt.
      apply tint_intro.
      apply tint_intro. } }
Qed.
(* END LENGTH *)