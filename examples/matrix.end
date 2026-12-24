# Matrices whose sizes are checked before the program runs

# M rows with N numbers each
def type Matrix for M: size, N: size = {rows: Array[Array[f64, N], M]}

def Matrix[M, N].build(f: mut (i32, i32) -> f64) -> Matrix[M, N] for M: size, N: size =
    {rows = Array.build(fn(i) => Array.build(fn(j) => f(i, j)))}

# The sizes in the middle must be the same: a 2 by 3 matrix times a 3 by 2 one is 2 by 2
def Matrix[M, N].times(self: Matrix[M, N], other: Matrix[N, L]) -> Matrix[M, L] for M: size, N: size, L: size =
    Matrix.build(fn(i, j) =>
        let sum = 0.0
        for k in range(0, N): sum = sum + self.rows[i][k] * other.rows[k][j]
        sum)

def Matrix[M, N].transposed(self: Matrix[M, N]) -> Matrix[N, M] for M: size, N: size =
    Matrix.build(fn(i, j) => self.rows[j][i])

# How large it is comes from where it is used
def identity() -> Matrix[N, N] for N: size = Matrix.build(fn(i, j) => if i == j: 1.0
else: 0.0)

def main() -> () =
    let a = Matrix(rows = [[1, 2, 3], [4, 5, 6]])
    let square = a.times(a.transposed())
    for row in square.rows: print(row)
    print(a.times(identity()).rows == a.rows)
    # a.times(a) is an error: expected `Matrix[3, _]`, found `Matrix[2, 3]`
