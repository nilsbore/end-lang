# exit: 101
# stderr: all threads wait for each other, so none can go on
def main() -> () =
    let (to_task, in_task) = channel()
    let (to_main, in_main) = channel()
    spawn(fn() =>
        for x in in_task: to_main.put(x))
    print("before")
    print(in_main.get())
    to_task.put(1)
