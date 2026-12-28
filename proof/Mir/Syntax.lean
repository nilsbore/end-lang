/-!
The last form of a program, as `src/mir/mod.rs` defines it. The numbers are the same: variables, blocks and types are positions in lists.
-/

namespace Mir

inductive Kind where
  | owned | borrowed | pointer
  deriving DecidableEq, Repr, Inhabited

structure Param where
  ty : Nat
  kind : Kind
  /-- A function that can change variables of the caller. -/
  isLent : Bool
  deriving DecidableEq, Repr, Inhabited

structure Signature where
  params : List Param
  result : Nat
  givesMut : Bool
  deriving DecidableEq, Repr, Inhabited

structure Field where
  offset : Nat
  ty : Nat
  deriving DecidableEq, Repr, Inhabited

structure Case where
  number : Int
  values : List Field
  deriving Repr, Inhabited

inductive Shape where
  /-- In a register, as this LLVM type. -/
  | plain (llvm : String)
  | text
  | handle
  | func (signature : Signature)
  | box (contents : Nat)
  | vec (element : Nat)
  | array (element : Nat) (count : Nat)
  | record (fields : List Field)
  | enum (tag : String) (cases : List Case)
  deriving Repr, Inhabited

structure Ty where
  name : String
  size : Nat
  counted : Bool
  shape : Shape
  deriving Repr, Inhabited

inductive Index where
  | const (n : Int)
  | var (id : Nat)
  deriving DecidableEq, Repr

inductive Step where
  /-- What is in a box. -/
  | inside
  | field (n : Nat)
  /-- A value of a case. -/
  | value (case : Nat) (n : Nat)
  /-- An `A | B | C` as an `A | B`. -/
  | part (ty : Nat)
  | element (index : Index)
  deriving DecidableEq, Repr

structure Place where
  /-- `none` stands for the variables of the caller. -/
  root : Option Nat
  path : List Step
  deriving DecidableEq, Repr

inductive Constant where
  | int | float | bool | char | text
  deriving DecidableEq, Repr

/-- Gives away an owner. -/
inductive Operand where
  | copy (place : Place)
  | move (id : Nat)
  | const (c : Constant) (ty : Nat)
  deriving Repr

/-- Is only looked at. -/
inductive Input where
  | read (place : Place)
  | const (c : Constant) (ty : Nat)
  deriving Repr

inductive Arg where
  | own (value : Operand)
  | borrow (value : Input)
  | mut (place : Place)
  /-- A function that may change something. -/
  | lend (place : Place)
  deriving Repr

/-- The place that somebody can change. -/
def Arg.mut? : Arg → Option Place
  | .mut place => some place
  | _ => none

inductive Callee where
  | func (symbol : String)
  | panic
  /-- The function that is lent as the first argument. -/
  | value
  deriving Repr

inductive Operator where
  | arithmetic (isAdd : Bool)
  | comparison
  deriving DecidableEq, Repr

inductive Value where
  | use (value : Operand)
  | borrow (place : Place)
  | address (place : Place)
  | widen (value : Operand)
  | boxed (value : Operand)
  | negate (value : Input)
  | not (value : Input)
  | binary (op : Operator) (left right : Input)
  | convert (value : Input)
  | length (place : Place)
  | record (items : List Operand)
  | case (n : Nat) (items : List Operand)
  | list (items : List Operand)
  | func (symbol : String)
  | closure (symbol : String) (args : List Arg)
  | call (callee : Callee) (args : List Arg)
  deriving Repr

inductive Op where
  | assign (target : Nat) (value : Value)
  | replace (place : Place) (value : Operand)
  | unique (place : Place)
  | release (id : Nat)
  deriving Repr

inductive End where
  | goto (target : Nat)
  | branch (yes no : Nat) (condition : Input)
  | switch (yes no : Nat) (place : Place) (cases : List Nat)
  | return
  | unreachable
  | stop
  deriving Repr, Inhabited

inductive LoanKind where
  /-- The variable has the same bits as the place. -/
  | like
  /-- It points at the place, or at a part of it. -/
  | at
  /-- It is a function that can change the place. -/
  | changes
  deriving DecidableEq, Repr

structure Loan where
  kind : LoanKind
  place : Place
  deriving DecidableEq, Repr

/-- What is known at some point of a function. -/
structure State where
  /-- The variables that have a value which can be used. -/
  live : List Nat := []
  /-- Functions that can only be released any more. -/
  stale : List Nat := []
  loans : List (Nat × Loan) := []
  /-- What has no other owners. -/
  alone : List Place := []
  /-- The cases that a value can have, if it is there at all. -/
  cases : List (Place × List Nat) := []
  deriving Repr, Inhabited

structure Block where
  entry : State
  ops : List Op
  «end» : End
  deriving Repr, Inhabited

structure Function where
  symbol : String
  signature : Signature
  captures : List Nat
  locals : List Param
  result : Nat
  blocks : List Block
  deriving Repr, Inhabited

structure Module where
  types : Array Ty
  functions : List Function
  /-- Every function that can be called. -/
  signatures : List (String × Signature)
  deriving Inhabited

end Mir
