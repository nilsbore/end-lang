# Timers, waiting, and waiting for something with a limit. Nothing here depends on how fast it runs
def ms(start: f64) -> i32 = i32((seconds() - start) * 1000)

# Many timers that start and stop, on several threads
def storm() -> i32 =
    let hits = Mutex.new(0)
    let hit = fn() => hits.change(fn(n) => n = n + 1)
    let tasks = collect(range(0, 8)).map(fn(i) => spawn(fn() =>
        for k in range(0, 30):
            let a = every(0.0005, hit)
            let b = after(0.0002 * f64(k), hit)
            let kept = [after(0.001, hit), every(0.001, fn() => sleep(0.0003))]
            sleep(0.0001 * f64(k % 7))))
    for task in tasks: task.wait()
    hits.get()

def owner() -> Cleanup =
    let text = "captured".repeat(2)
    every(10.0, fn() => print(text))

def main() -> () =
    let start = seconds()
    sleep(0.03)
    print(ms(start) >= 30)
    sleep(-1.0)
    # Stops at the end of the block
    let count = Mutex.new(0)
    if true:
        let clock = every(0.005, fn() => count.change(fn(n) => n = n + 1))
        while count.get() < 5: sleep(0.001)
    let then = count.get()
    sleep(0.03)
    # One call can have been on its way
    print(count.get() - then < 2)

    # Only one at a time, however slow it is
    let (inside, most) = (Mutex.new(0), Mutex.new(0))
    let (put, get) = channel()
    if true:
        let slow = every(0.002, fn() =>
            let now = inside.change(fn(n) =>
                n = n + 1
                n)
            most.change(fn(most) => most = max(most, now))
            sleep(0.008)
            inside.change(fn(n) => n = n - 1)
            put.put(()))
        for _ in range(0, 4): get.get()
    print(most.get())

    let (put, get) = channel()
    let once = after(0.01, fn() => put.put("after"))
    let never = after(3600.0, fn() => print("never"))
    print((get.getWithin(20.0), get.getWithin(0.01).isErr()))
    let late = spawn(fn() =>
        sleep(0.02)
        put.put("late"))
    print(get.get())
    match get.getWithin(0.0):
    | Err(TimedOut(e)) => print(e)
    | _ => print("?")
    let (sender, closed): (Sender[i32], Receiver[i32]) = channel()
    let holder = spawn(fn() =>
        sleep(0.01)
        sender.isOpen())
    print(storm() > 0)
    let far = owner()
    # Waiting for a timer is not waiting for ever
    let (done, wait) = channel()
    let last = after(0.02, fn() => done.put(1))
    print(wait.get())
    print((ms(start) < 60000, spawn(fn() => sleep(0.001)).wait()))
