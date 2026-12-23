//! Runs independent work on several threads.

use std::sync::atomic::{AtomicUsize, Ordering};

/// Deeply nested programs need deep recursion. This is address space, not memory in use.
pub const STACK_SIZE: usize = 256 << 20;

/// `work` applied to every item. The results are in the order of the items, whatever order the
/// work was done in.
pub fn map<T: Sync, R: Send>(threads: usize, items: &[T], work: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let worker = || {
        let mut results = Vec::new();
        loop {
            let index = next.fetch_add(1, Ordering::Relaxed);
            match items.get(index) {
                Some(item) => results.push((index, work(item))),
                None => return results,
            }
        }
    };
    let threads = threads.min(items.len());
    if threads <= 1 {
        return worker().into_iter().map(|(_, result)| result).collect();
    }
    let mut results = std::thread::scope(|scope| {
        let start = || {
            let builder = std::thread::Builder::new().stack_size(STACK_SIZE);
            builder.spawn_scoped(scope, worker).expect("a thread should start")
        };
        let handles: Vec<_> = (0..threads).map(|_| start()).collect();
        let finish = |handle: std::thread::ScopedJoinHandle<'_, _>| match handle.join() {
            Ok(results) => results,
            Err(panic) => std::panic::resume_unwind(panic),
        };
        handles.into_iter().flat_map(finish).collect::<Vec<_>>()
    });
    results.sort_by_key(|(index, _)| *index);
    results.into_iter().map(|(_, result)| result).collect()
}

#[cfg(test)]
mod tests {
    #[test]
    fn results_keep_their_order() {
        let items: Vec<usize> = (0..1000).collect();
        for threads in [1, 2, 8] {
            let doubled = super::map(threads, &items, |item| item * 2);
            assert!(doubled.iter().enumerate().all(|(index, value)| *value == index * 2));
        }
    }
}
